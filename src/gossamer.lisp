;;;; gossamer.lisp -- memory the collector never moves, for secrets
;;;;
;;;; Backends:
;;;;   SBCL   static vectors (sb-int:make-static-vector): outside the moving dynamic
;;;;          space, so a collection never copies them.  FIXED-P asks whether an object
;;;;          lies outside dynamic space.  SBCL 2.2 cannot free a static vector, so
;;;;          short-lived buffers come from a pool (WITH-FIXED-SCRATCH) and are wiped
;;;;          and reused, never abandoned.
;;;;   modus  (hosted Linux) a SECRET ARENA: private anonymous mmap chunks, mlock'd, kept
;;;;          out of core dumps (MADV_DONTDUMP) and zeroed in a forked child
;;;;          (MADV_WIPEONFORK).  Buffers are ordinary Lisp vectors whose headers are
;;;;          written into the arena -- every modus collector forwards only words that
;;;;          point into the region it is collecting, so an object outside every region
;;;;          is never moved, copied or scanned.  FIXED-P is an address-range test.
;;;;          :OCTETS are u8 vectors; :FIXNUMS are general vectors holding only fixnums
;;;;          (immediates: the collector never needs to see them).  :UB64 is refused --
;;;;          on modus a value past the fixnum range is a heap bignum, and a pointer
;;;;          stored in the arena would dangle.
;;;;   modus  (bare metal) the same arena, its chunks taken from the board's STATIC
;;;;          REGION (modus %STATIC-ALLOC: RAM the memory map gives no collector, zeroed
;;;;          when handed out).  No swap and no core dump to keep secrets out of.
;;;;          An image without a static region has no backend: FIXED-BACKEND is :NONE
;;;;          and CHECK-FIXED signals unless *ALLOW-UNFIXED* -- secret code fails loudly
;;;;          rather than pretending.
;;;;   Either arena belongs to ONE process (one boot): a saved core does not carry it.
;;;;   A restored image starts a fresh one (MODUS:ADD-RESTORE-HOOK), so a secret made
;;;;   before SAVE-IMAGE is gone after it -- make keys after the restore.
;;;;
;;;; SBCL'S STATIC SPACE IS SMALL AND NEVER RECLAIMED: 1 MB on a stock build, about
;;;; 21,800 32-byte vectors, and a static vector that becomes garbage is still there.
;;;; So MAKE-FIXED-* and FIXED-COPY are for the few long-lived secrets (an identity key,
;;;; a DRBG's state); anything per-operation -- a derived key, an ephemeral key, a
;;;; conversation key -- comes from the pool (ACQUIRE / POOLED-COPY / WITH-FIXED-SCRATCH)
;;;; and goes back (RELEASE / FREE).  A pool only grows to the peak number in use.
;;;;
;;;; What this does not do: it cannot see secrets held as immediate values (fixnums in
;;;; registers or stack slots).  Code on the secret path keeps them in fixed limb
;;;; buffers, and a stack scrub is a separate, platform-level job.

(defpackage #:gossamer
  (:use #:cl)
  (:export #:fixed-backend #:fixed-p #:check-fixed #:not-fixed #:*allow-unfixed*
           #:make-fixed-octets #:make-fixed-ub64 #:make-fixed-fixnums
           #:wipe #:with-fixed-scratch #:fixed-copy #:pool-stats #:acquire #:release
           #:pooled-copy #:free #:static-bytes-used #:own #:disown))

(in-package #:gossamer)

(defvar *allow-unfixed* nil
  "When true, CHECK-FIXED accepts objects it cannot verify (on a platform with no
fixed memory, or for tests).  Never true in production on the secret path.")

(define-condition not-fixed (error)
  ((object :initarg :object :reader not-fixed-object)
   (what :initarg :what :reader not-fixed-what))
  (:report (lambda (c s)
             (format s "~a is not in fixed memory~@[ (~a)~]: a secret was copied onto the moving heap"
                     (let ((o (not-fixed-object c)))
                       (if (typep o 'array) (format nil "a ~a of length ~a" (type-of o) (length o)) (type-of o)))
                     (not-fixed-what c)))))

(defun fixed-backend ()
  #+sbcl :sbcl-static
  #+modus (if (%arena-available-p) :modus-arena :none)
  #-(or sbcl modus) :none)

;;; ---------------------------------------------------------------------------
;;; The modus secret arena.
;;; ---------------------------------------------------------------------------

;;; MODUS THREADS SHARE NO HEAP STATE: a thread may not store a pointer to one of its
;;; own objects into a structure another thread can reach (the collector of the
;;; thread that owns the object would not update it).  So on modus NOTHING of the
;;; pool or the arena lives on the heap: chunk ranges, free-list heads and counters
;;; are raw words in an arena CONTROL PAGE, a free buffer is linked through the
;;; 8-byte padding word after its header, and a spinlock word in the control page
;;; (XCHG-MEM, as modus's own atomics) guards them.  Every store is a raw integer
;;; into arena memory -- no thread ever publishes a heap pointer.
;;;
;;; Control page:  +0 lock   +8 bump pointer   +16 bump end   +24 buffers allocated
;;;   +32 buffers free   +40 range count   +48 ranges (start, end) x 64
;;;   +1088 bucket count   +1096 buckets (kind-code, length, free-list head) x 256

#+modus
(progn
  (defconstant +arena-chunk+ (* 1024 1024))
  (defconstant +ctl-size+ 8192)
  (defvar *ctl* 0 "Raw address of the arena's control page; 0 when there is no arena.")
  (defvar *arena-source* nil "Where the arena's chunks come from: :MMAP, :STATIC or NIL.")
  (defvar *no-arena* nil
    "True once this boot is known to have no room for an arena: the board's static region was asked
and refused.  (It never grows, so the answer stands until a restore.)  Without this every ACQUIRE and
RELEASE looked for an arena again -- package and symbol lookups by name, the machine's name searched --
which on a board without one cost more than the hash the buffer was for.")

  (defun %baked (name)
    "A function baked into the modus image, or NIL.  Syscalls are issued through one:
an intrinsic SYSCALL in runtime-compiled code does not return the kernel's answer.
A board image names its kernel functions from CL-USER; the hosted CLI keeps them in
MODUS-INT, and looking only in CL-USER left a hosted image with no arena at all.  A
board image's runtime functions are not fbound in CL-USER; the few meant for libraries
are bound in MODUS (%STATIC-ALLOC among them)."
    (dolist (pkg '("COMMON-LISP-USER" "MODUS-INT" "MODUS"))
      (let ((s (and (find-package pkg) (find-symbol name pkg))))
        (when (and s (fboundp s)) (return (symbol-function s))))))

  (defun %syscall (n a b c d)
    (funcall (or (%baked "%GC-SAFE-BLOCK-6") (error "gossamer: this modus image has no syscall path"))
             n a b c d))

  (defun %darwin-host-p ()
    "True in a Darwin image (MODUS_DARWIN): its syscalls go to the macOS shim.  %LAYOUT is
folded to a constant by the image's compiler, as gc.lisp reads it."
    (eql 1 (%layout :darwin 0)))

  (defun %arena-numbers ()
    "(mmap mlock madvise) for this architecture, or NIL.  On Darwin the shim serves mlock
at its own number (1020: Linux's aarch64 mlock, 228, faults there), and madvise is NIL:
macOS has neither MADV_DONTDUMP nor MADV_WIPEONFORK."
    (and (member :linux *features*)
         (let ((m (string-downcase (or (ignore-errors (machine-type)) ""))))
           (cond ((search "x86_64" m) '(9 149 28))
                 ((or (search "aarch64" m) (search "arm64" m))
                  (if (%darwin-host-p) '(222 1020 nil) '(222 228 233)))
                 ((search "riscv64" m) '(222 228 233))))))   ; the generic ABI's, as aarch64

  (defun %no-mmap-machine-p ()
    "True on a machine known to have no entry in %ARENA-NUMBERS, whatever the system."
    (let ((m (string-downcase (or (ignore-errors (machine-type)) ""))))
      (and (plusp (length m))
           (not (search "x86_64" m)) (not (search "aarch64" m)) (not (search "arm64" m))
           (not (search "riscv64" m)))))

  (defun %arena-available-p ()
    ;; The init at load time can run before the image's syscall path is bound (then it
    ;; takes the static branch and gets nothing), so the first use retries it.
    (cond ((/= *ctl* 0) t)
          (*no-arena* nil)
          (t (%arena-init) (/= *ctl* 0))))

  (defconstant +static-chunk+ (* 256 1024)
    "A bare-metal arena chunk: the static region is a few MB for everything that must
not move, so it is taken a little at a time.")

  (defun %static-chunk (size)
    "Raw address of SIZE zeroed bytes of the board's static region, or NIL.  The second value is
true when there is a region to ask (so NIL is its answer, not a lookup made too early)."
    (let ((f (%baked "%STATIC-ALLOC")))
      (if f
          (let ((a (funcall f size))) (values (and (integerp a) (> a 0) a) t))
          (values nil nil))))

  (defun %on-restore (fn)
    "Run FN after this image is saved and restored (modus's restore hooks), if it can."
    (let* ((pkg (find-package "MODUS"))
           (add (and pkg (find-symbol "ADD-RESTORE-HOOK" pkg))))
      (when (and add (fboundp add)) (funcall add fn))))

  (defmacro %ctl (off) `(mem-ref (+ *ctl* ,off) :u64))

  (defun %mmap-secret (size)
    "SIZE bytes of private, zeroed, locked memory, kept out of core dumps and wiped in
a forked child.  Returns the raw address."
    (destructuring-bind (mmap mlock madvise) (%arena-numbers)
      ;; PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS (Linux ignores the fd of an
      ;; anonymous map, so the 0 the syscall path passes is fine)
      (let ((raw (%syscall mmap 0 size 3 #x22)))
        (when (or (not (integerp raw)) (< raw 4096))
          (error "gossamer: mmap for the secret arena failed (~a)" raw))
        (when mlock (%syscall mlock raw size 0 0))  ; may fail under RLIMIT_MEMLOCK: best effort
        (when madvise                               ; Linux only
          (%syscall madvise raw size 16 0)         ; MADV_DONTDUMP
          (%syscall madvise raw size 18 0))        ; MADV_WIPEONFORK
        raw)))

  (defun %arena-init ()
    (when (zerop *ctl*)
      (cond ((and (%arena-numbers) (%baked "%GC-SAFE-BLOCK-6"))
             (setf *ctl* (%mmap-secret +ctl-size+) *arena-source* :mmap))
            (t (multiple-value-bind (raw asked) (%static-chunk +ctl-size+)
                 (cond (raw (setf *ctl* raw *arena-source* :static))
                       ;; where there is an mmap path it may only not be bound yet: keep trying.
                       ;; (:LINUX in *FEATURES* does not tell: a bare board's image has it too.)
                       ((and asked (%no-mmap-machine-p)) (setf *no-arena* t))))))))

  (defun %arena-lock ()
    (let ((a *ctl*))
      (loop (if (zerop (xchg-mem a 1))
                (return)
                (loop (if (zerop (mem-ref a :u8)) (return) (pause)))))))

  (defun %arena-unlock () (mfence) (setf (%ctl 0) 0))

  (defmacro %with-arena-lock (&body body)
    `(progn (%arena-lock) (unwind-protect (progn ,@body) (%arena-unlock))))

  (defun %arena-grow (bytes)
    "Map (or, on a board, take) another chunk and make it the bump region.  Lock held."
    (let* ((chunk (if (eq *arena-source* :mmap) +arena-chunk+ +static-chunk+))
           (size (* chunk (ceiling bytes chunk)))
           (raw (if (eq *arena-source* :mmap)
                    (%mmap-secret size)
                    (or (%static-chunk size)
                        (error "gossamer: the static region has no room for another ~d bytes" size))))
           (i (%ctl 40)))
      (when (>= i 64) (error "gossamer: the secret arena has run out of range slots"))
      (setf (%ctl (+ 48 (* 16 i))) raw
            (%ctl (+ 56 (* 16 i))) (+ raw size)
            (%ctl 40) (1+ i)
            (%ctl 8) raw
            (%ctl 16) (+ raw size))))

  (defun %arena-bump (bytes)
    "Raw address of BYTES (rounded to 16) of fresh arena.  Lock held."
    (let ((bytes (* 16 (ceiling bytes 16))))
      (when (> (+ (%ctl 8) bytes) (%ctl 16)) (%arena-grow bytes))
      (let ((raw (%ctl 8)))
        (setf (%ctl 8) (+ raw bytes))
        raw)))

  (defun %kind-code (kind) (ecase kind (:octets 1) (:fixnums 2) (:ub64 3)))

  (defun %arena-new (kind n)
    "A fresh zeroed vector: header (N << 8) | SUBTAG, 8 bytes of padding (the free-list
link), then the elements.  Lock held.  Where a vector's elements start at 8 (riscv64) the
padding is at the end instead and the link overlays a wiped element: acquiring zeroes it."
    (multiple-value-bind (subtag bytes)
        (ecase kind
          (:octets (values #x11 (+ 16 n)))
          (:fixnums (values #x32 (+ 16 (* 8 n))))
          (:ub64 (error "gossamer: no (unsigned-byte 64) buffers on modus (a value past the ~
                         fixnum range would be a heap bignum the arena cannot hold)")))
      (let ((raw (%arena-bump bytes)))
        (setf (mem-ref raw :u32) (logior (ash (logand n #xFFFFFF) 8) subtag)
              (mem-ref (+ raw 4) :u32) (ash n -24))
        (setf (%ctl 24) (1+ (%ctl 24)))
        (%word->val (logior raw 9)))))

  (defun %bucket (kind n)
    "Address of the free-list entry for (KIND, N), made if new.  Lock held."
    (let ((code (%kind-code kind)) (nb (%ctl 1088)))
      (dotimes (j nb)
        (let ((e (+ *ctl* 1096 (* 24 j))))
          (when (and (= (mem-ref e :u64) code) (= (mem-ref (+ e 8) :u64) n))
            (return-from %bucket e))))
      (when (>= nb 256) (error "gossamer: too many distinct buffer sizes"))
      (let ((e (+ *ctl* 1096 (* 24 nb))))
        (setf (mem-ref e :u64) code (mem-ref (+ e 8) :u64) n (mem-ref (+ e 16) :u64) 0
              (%ctl 1088) (1+ nb))
        e)))

  (defun %arena-acquire (kind n)
    (%with-arena-lock
      (let* ((e (%bucket kind n)) (head (mem-ref (+ e 16) :u64)))
        (if (zerop head)
            (%arena-new kind n)
            (progn (setf (mem-ref (+ e 16) :u64) (mem-ref (+ head 8) :u64)
                         (mem-ref (+ head 8) :u64) 0
                         (%ctl 32) (1- (%ctl 32)))
                   (%word->val (logior head 9)))))))

  (defun %arena-release (kind n buffer)
    (fill buffer 0)
    (let ((raw (- (%val->word buffer) 9)))
      (%with-arena-lock
        (let ((e (%bucket kind n)))
          (setf (mem-ref (+ raw 8) :u64) (mem-ref (+ e 16) :u64)
                (mem-ref (+ e 16) :u64) raw
                (%ctl 32) (1+ (%ctl 32)))))))

  (defun %in-arena-p (object)
    (let ((w (%val->word object)))
      (and (= (logand w 15) 9) (/= *ctl* 0)
           (dotimes (i (%ctl 40) nil)
             (when (and (<= (%ctl (+ 48 (* 16 i))) w) (< w (%ctl (+ 56 (* 16 i)))))
               (return t))))))

  (%arena-init)
  ;; a restored image has none of the saved one's arena: start another
  (%on-restore (lambda () (setf *ctl* 0 *no-arena* nil) (%arena-init))))

;;; ---------------------------------------------------------------------------
;;; Allocation (long-lived: keys, pool slabs).
;;; ---------------------------------------------------------------------------

(defvar *static-bytes* 0 "Bytes of fixed memory ever allocated (never reclaimed on SBCL).")

(defun static-bytes-used () *static-bytes*)

(defun %alloc (n element-type)
  (incf *static-bytes* (* n (if (equal element-type '(unsigned-byte 8)) 1 8)))
  #+sbcl (sb-int:make-static-vector n :element-type element-type :initial-element 0)
  #+modus (if (%arena-available-p)
              (%with-arena-lock
                (%arena-new (cond ((equal element-type '(unsigned-byte 8)) :octets)
                                  ((eq element-type 'fixnum) :fixnums)
                                  (t :ub64))
                            n))
              (make-array n :element-type element-type :initial-element 0))
  #-(or sbcl modus) (make-array n :element-type element-type :initial-element 0))

(defun make-fixed-octets (n) "A zeroed fixed (unsigned-byte 8) vector of length N." (%alloc n '(unsigned-byte 8)))
(defun make-fixed-ub64 (n) "A zeroed fixed (unsigned-byte 64) vector of length N." (%alloc n '(unsigned-byte 64)))
(defun make-fixed-fixnums (n) "A zeroed fixed FIXNUM vector of length N." (%alloc n 'fixnum))

(defun fixed-p (object)
  "True when OBJECT lives in memory the collector never moves."
  #+sbcl (and (typep object '(simple-array * (*)))
              (not (sb-kernel::dynamic-space-obj-p object)))
  #+modus (and (vectorp object) (%in-arena-p object))
  #-(or sbcl modus) (declare (ignore object))
  #-(or sbcl modus) nil)

(defun check-fixed (object &optional what)
  "Assert that OBJECT is in fixed memory; signal NOT-FIXED otherwise.  Returns OBJECT.
Put this where a secret enters a function: it is the line that says \"this is a
secret\" in the source and enforces it at run time."
  (unless (or (fixed-p object) *allow-unfixed*)
    (error 'not-fixed :object object :what what))
  object)

(defun wipe (&rest buffers)
  "Zero each buffer in place (NILs are skipped).  Returns NIL."
  (dolist (b buffers) (when b (fill b 0)))
  nil)

(defun fixed-copy (source &key (start 0) end)
  "A new fixed octet vector holding SOURCE[START,END).  For bringing a secret that
arrived on the heap (from a file, a socket) into fixed memory once, at the edge."
  (let* ((end (or end (length source)))
         (out (make-fixed-octets (- end start))))
    (replace out source :start2 start :end2 end)
    out))

;;; ---------------------------------------------------------------------------
;;; Scratch pool.  Buffers are keyed by (element-type . length).  A buffer is wiped
;;; when it is released, so whatever is in the pool is zero.
;;; ---------------------------------------------------------------------------

;;; The free lists: one for each kind and length.  Short buffers (every hash, MAC and field
;;; scratch) are found by index; the rest by one EQL lookup.
(defconstant +pool-short+ 384 "Lengths below this have a free list of their own in *POOL-SHORT*.")
(defvar *pool-short* (make-array (* 3 +pool-short+) :initial-element nil))
(defvar *pool-long* (make-hash-table) "3 x length + the kind's index -> free list.")

(declaim (inline %pool-index))
(defun %pool-index (kind n)
  (+ (* 3 n) (ecase kind (:octets 0) (:fixnums 1) (:ub64 2))))

(defun %pool-pop (kind n)
  "A free buffer of KIND and length N, or NIL.  Pool lock held."
  (let ((i (%pool-index kind n)))
    (if (< n +pool-short+)
        (let ((l (svref *pool-short* i)))
          (when l (setf (svref *pool-short* i) (cdr l)) (car l)))
        (pop (gethash i *pool-long*)))))

(defun %pool-push (kind n buffer)
  "Put the wiped BUFFER back.  Pool lock held."
  (let ((i (%pool-index kind n)))
    (if (< n +pool-short+)
        (push buffer (svref *pool-short* i))
        (push buffer (gethash i *pool-long*)))))

;; :NATRIUM-SINGLE-THREAD is for an image with one thread (the Palm signer): there the
;; lock would only cost, and on modus naming SB-THREAD installs the whole SBCL shim
;; surface into the image.
(defvar *pool-lock*
  #+(and sb-thread (not natrium-single-thread)) (sb-thread:make-mutex :name "fixed pool")
  #-(and sb-thread (not natrium-single-thread)) nil)
(defvar *pool-allocated* 0)

(defmacro %with-pool-lock (&body body)
  #+(and sb-thread (not natrium-single-thread)) `(sb-thread:with-mutex (*pool-lock*) ,@body)
  #-(and sb-thread (not natrium-single-thread)) `(progn ,@body))

(defun %element-type (kind)
  (ecase kind (:octets '(unsigned-byte 8)) (:ub64 '(unsigned-byte 64)) (:fixnums 'fixnum)))

(defun %acquire (kind n)
  #+modus (when (%arena-available-p) (return-from %acquire (%arena-acquire kind n)))
  (or (%with-pool-lock (%pool-pop kind n))
      (progn (%with-pool-lock (incf *pool-allocated*))
             (%alloc n (%element-type kind)))))

(defun %release (kind n buffer)
  #+modus (when (%arena-available-p) (return-from %release (%arena-release kind n buffer)))
  (fill buffer 0)
  (%with-pool-lock (%pool-push kind n buffer)))

(defun acquire (kind n)
  "A zeroed fixed buffer of KIND (:octets :ub64 :fixnums) and length N from the pool.
Pair every ACQUIRE with a RELEASE in an UNWIND-PROTECT cleanup; WITH-FIXED-SCRATCH
does this for you when the set of buffers is known lexically."
  (%acquire kind n))

(defun release (kind n buffer)
  "Wipe BUFFER and return it to the pool."
  (%release kind n buffer))

(defun %kind-of (buffer)
  ;; on modus a fixnum or u64 array is a general vector, and both type specifiers
  ;; match it: there, anything that is not octets is :FIXNUMS
  #+modus (if (typep buffer '(simple-array (unsigned-byte 8) (*))) :octets :fixnums)
  #-modus
  (etypecase buffer
    ((simple-array (unsigned-byte 8) (*)) :octets)
    ((simple-array (unsigned-byte 64) (*)) :ub64)
    ((simple-array fixnum (*)) :fixnums)))

(defun pooled-copy (source &key (start 0) end)
  "A pooled fixed octet buffer holding SOURCE[START,END); FREE it when done.  The
form for bringing a transient secret into fixed memory."
  (let* ((end (or end (length source)))
         (out (%acquire :octets (- end start))))
    (replace out source :start2 start :end2 end)
    out))

(defun free (buffer)
  "Wipe BUFFER and return it to the pool (it must have come from ACQUIRE or
POOLED-COPY).  NIL is ignored."
  (when buffer (%release (%kind-of buffer) (length buffer) buffer))
  nil)

(defun own (owner &rest buffers)
  "Tie pooled BUFFERS to OWNER: when OWNER becomes garbage, the buffers are wiped and
returned to the pool.  For secrets held by an object that can be dropped without an
explicit wipe (an abandoned handshake, a forgotten keypair) -- on SBCL a pooled
buffer that is never returned is lost for good.  The finalizer closes over the
buffers, never OWNER.  Call DISOWN before freeing the buffers yourself.  Returns OWNER."
  #+sbcl (when buffers
           (sb-ext:finalize owner (lambda () (mapc #'free buffers)) :dont-save t))
  #-sbcl (declare (ignore buffers))
  owner)

(defun disown (owner)
  "Cancel OWN's finalizer for OWNER (before an explicit FREE of its buffers)."
  #+sbcl (sb-ext:cancel-finalization owner)
  #-sbcl (declare (ignore owner))
  owner)

(defun pool-stats ()
  "(values buffers-ever-allocated buffers-currently-free)"
  #+modus (when (%arena-available-p)
            (return-from pool-stats (values (%ctl 24) (%ctl 32))))
  (%with-pool-lock
    (values *pool-allocated*
            (+ (loop for v across *pool-short* sum (length v))
               (loop for v being the hash-values of *pool-long* sum (length v))))))

(defmacro with-fixed-scratch ((&rest specs) &body body)
  "SPECS are (VAR KIND LENGTH), KIND one of :OCTETS :UB64 :FIXNUMS.  Each VAR is bound
to a zeroed fixed buffer from the pool for BODY's extent, and wiped and returned to
the pool on every exit, normal or not."
  (let ((cleanups '()))
    (dolist (s specs) (destructuring-bind (var kind n) s (push `(%release ,kind ,n ,var) cleanups)))
    `(let ,(loop for (var kind n) in specs collect `(,var (%acquire ,kind ,n)))
       (unwind-protect (progn ,@body)
         ,@cleanups))))

;;; ---------------------------------------------------------------------------
;;; The keychain: secrets kept by the system between runs, read straight into fixed memory.
;;; ---------------------------------------------------------------------------
;;;
;;; A secret that outlives the process (an identity key) is kept by the platform's keychain, not in a
;;; file: KEYCHAIN-KEEP hands it over, KEYCHAIN-RECALL reads it back INTO A FIXED BUFFER -- the keychain
;;; writes the bytes there in place, so they are never on the moving heap, not even for a moment.  Every
;;; address the keychain is given is a fixed buffer's (the name too), which no collection can move between
;;; taking the address and the call.
;;;
;;; Backends:
;;;   modus on Darwin (macOS, iOS: MODUS_DARWIN)  the system keychain, through the shim's pseudo-syscalls
;;;          1030 (get: name, buffer, capacity -> length, 0 for none) and 1031 (put: name, buffer, length
;;;          -> 1 stored) -- host/macos/modus-keychain.m, generic passwords, accessible after first unlock.
;;;   anything else  *KEYCHAIN*, when a program supplies one (a test, another platform's store); otherwise
;;;          none, and KEYCHAIN-KEEP / -RECALL signal NO-KEYCHAIN rather than pretend.

(export '(*keychain* keychain-available-p keychain-keep keychain-recall no-keychain))

(define-condition no-keychain (error) ()
  (:report "gossamer: this platform has no keychain (and *KEYCHAIN* names none)"))

(defvar *keychain* nil
  "A keychain of the program's own, or NIL for the platform's: a cons (GET . PUT).  GET is called with
(NAME BUFFER), BUFFER a fixed octet vector to fill, and returns how many bytes it wrote (0: none kept);
PUT with (NAME BUFFER LENGTH), and returns true if it kept them.")

(defun %native-keychain-p ()
  #+modus (and (ignore-errors (%darwin-host-p)) (%arena-available-p) t)
  #-modus nil)

(defun keychain-available-p ()
  "Whether secrets can be kept between runs here."
  (or (and *keychain* t) (%native-keychain-p)))

#+modus
(defun %data-address (fixed)
  "The raw address of a fixed octet vector's first element (its header, 8 bytes of padding, then the bytes)."
  (+ (%val->word fixed) 7))

(defun %fixed-cstring (name)
  "NAME as a NUL-terminated string of octets, in a pooled fixed buffer (release it)."
  (let* ((n (length name)) (b (%acquire :octets (1+ n))))
    (dotimes (i n b) (setf (aref b i) (logand #xff (char-code (char name i)))))))

(defun keychain-keep (name secret)
  "Keep the octets SECRET under NAME, replacing what was kept there.  True if the keychain took them.  A
SECRET not in fixed memory is copied into a pooled fixed buffer for the call (and that wiped after)."
  (cond (*keychain*
         (funcall (cdr *keychain*) name secret (length secret)))
        ((%native-keychain-p)
         #+modus
         (let ((cname (%fixed-cstring name))
               (data (if (fixed-p secret) secret (pooled-copy secret))))
           (unwind-protect
                (eql 1 (%syscall 1031 (%data-address cname) (%data-address data) (length secret) 0))
             (%release :octets (length cname) cname)
             (unless (eq data secret) (free data)))))
        (t (error 'no-keychain))))

(defun keychain-recall (name &key (max 512))
  "The secret kept under NAME, in a fixed octet vector of its own length (the caller's to keep -- or FREE),
or NIL if none is kept.  At most MAX bytes."
  (cond (*keychain*
         (with-fixed-scratch ((buf :octets max))
           (let ((n (funcall (car *keychain*) name buf)))
             (and (integerp n) (plusp n) (fixed-copy buf :end n)))))
        ((%native-keychain-p)
         #+modus
         (let ((cname (%fixed-cstring name)))
           (unwind-protect
                (with-fixed-scratch ((buf :octets max))
                  (let ((n (%syscall 1030 (%data-address cname) (%data-address buf) max 0)))
                    (and (integerp n) (plusp n) (<= n max) (fixed-copy buf :end n))))
             (%release :octets (length cname) cname))))
        (t (error 'no-keychain))))
