;;;; blake3.lisp — BLAKE3: the hash, keyed hash and key derivation modes, with
;;;; extendable output.  Pure Common Lisp, no dependencies.  Follows the BLAKE3
;;;; paper's reference implementation: a chunk state plus a stack of subtree
;;;; chaining values, merged as chunks complete, so input streams in any pieces.
;;;;
;;;; FIXNUM-SAFE BY CONSTRUCTION, like digests.lisp: every word is a u32, every
;;;; left shift masks before it shifts (%SHL32 via %ROL32), so the same code runs
;;;; on modus's 62-bit fixnums and in SBCL machine words.
;;;;
;;;; BLAKE3 hashes public data in its users so far (Scruple consensus ids), so the
;;;; scratch is ordinary heap memory.  The keyed mode's key is copied into the
;;;; state's chaining value, which is NOT wiped; don't use it for long-lived secrets.

(in-package #:natrium)

(defconstant +b3-block-len+ 64)
(defconstant +b3-chunk-len+ 1024)
(defconstant +b3-chunk-start+ 1)
(defconstant +b3-chunk-end+ 2)
(defconstant +b3-parent+ 4)
(defconstant +b3-root+ 8)
(defconstant +b3-keyed-hash+ 16)
(defconstant +b3-derive-key-context+ 32)
(defconstant +b3-derive-key-material+ 64)

(deftype %b3-words (n) `(simple-array (unsigned-byte 32) (,n)))

(defun %b3-iv ()
  (make-array 8 :element-type '(unsigned-byte 32)
                :initial-contents '(#x6A09E667 #xBB67AE85 #x3C6EF372 #xA54FF53A
                                    #x510E527F #x9B05688C #x1F83D9AB #x5BE0CD19)))

(defparameter *b3-msg-permutation*
  (make-array 16 :element-type '(unsigned-byte 8)
                 :initial-contents '(2 6 3 10 7 0 4 13 1 11 12 5 9 14 15 8)))

(declaim (inline %ror32))
(defun %ror32 (x n)
  (declare (type (unsigned-byte 32) x) (type (integer 1 31) n))
  (%rol32 x (- 32 n)))

(defun %b3-g (v a b c d mx my)
  (declare (type (%b3-words 16) v) (type (unsigned-byte 32) mx my) (type fixnum a b c d))
  (setf (aref v a) (%add32 (aref v a) (aref v b) mx)
        (aref v d) (%ror32 (logxor (aref v d) (aref v a)) 16)
        (aref v c) (%add32 (aref v c) (aref v d))
        (aref v b) (%ror32 (logxor (aref v b) (aref v c)) 12)
        (aref v a) (%add32 (aref v a) (aref v b) my)
        (aref v d) (%ror32 (logxor (aref v d) (aref v a)) 8)
        (aref v c) (%add32 (aref v c) (aref v d))
        (aref v b) (%ror32 (logxor (aref v b) (aref v c)) 7)))

(defun %b3-compress (cv block counter block-len flags)
  "The BLAKE3 compression function: CV (8 words), BLOCK (16 words), a 64-bit
   COUNTER, BLOCK-LEN and FLAGS.  Returns the full 16-word output; words 0-7 are
   the next chaining value."
  (declare (type (%b3-words 8) cv) (type (%b3-words 16) block))
  (let ((v (make-array 16 :element-type '(unsigned-byte 32)))
        (m (copy-seq block))
        (iv (%b3-iv)))
    (replace v cv)
    (setf (aref v 8) (aref iv 0) (aref v 9) (aref iv 1)
          (aref v 10) (aref iv 2) (aref v 11) (aref iv 3)
          (aref v 12) (logand counter #xffffffff)
          (aref v 13) (logand (ash counter -32) #xffffffff)
          (aref v 14) block-len
          (aref v 15) flags)
    (dotimes (round 7)
      (%b3-g v 0 4 8 12 (aref m 0) (aref m 1))
      (%b3-g v 1 5 9 13 (aref m 2) (aref m 3))
      (%b3-g v 2 6 10 14 (aref m 4) (aref m 5))
      (%b3-g v 3 7 11 15 (aref m 6) (aref m 7))
      (%b3-g v 0 5 10 15 (aref m 8) (aref m 9))
      (%b3-g v 1 6 11 12 (aref m 10) (aref m 11))
      (%b3-g v 2 7 8 13 (aref m 12) (aref m 13))
      (%b3-g v 3 4 9 14 (aref m 14) (aref m 15))
      (when (< round 6)
        (let ((p (make-array 16 :element-type '(unsigned-byte 32))))
          (dotimes (i 16) (setf (aref p i) (aref m (aref *b3-msg-permutation* i))))
          (setf m p))))
    (dotimes (i 8 v)
      (setf (aref v i) (logxor (aref v i) (aref v (+ i 8)))
            (aref v (+ i 8)) (logxor (aref v (+ i 8)) (aref cv i))))))

(defun %b3-words-of (bytes start nbytes nwords)
  "NBYTES of BYTES at START as NWORDS little-endian u32s, zero-padded."
  (let ((w (make-array nwords :element-type '(unsigned-byte 32) :initial-element 0)))
    (dotimes (i nbytes w)
      (let ((wi (floor i 4)))
        (setf (aref w wi) (logior (aref w wi) (%shl32 (aref bytes (+ start i)) (* 8 (mod i 4)))))))))

(defun %b3-cv8 (words) (subseq words 0 8))

;;; An "output": everything needed to finish a node as a chaining value or as the root.
(defstruct (b3-output (:constructor %make-b3-output (cv block counter block-len flags)))
  cv block counter block-len flags)

(defun %b3-output-cv (o)
  (%b3-cv8 (%b3-compress (b3-output-cv o) (b3-output-block o) (b3-output-counter o)
                         (b3-output-block-len o) (b3-output-flags o))))

(defun %b3-parent-output (left-cv right-cv key-words flags)
  (let ((block (make-array 16 :element-type '(unsigned-byte 32))))
    (replace block left-cv)
    (replace block right-cv :start1 8)
    (%make-b3-output key-words block 0 +b3-block-len+ (logior +b3-parent+ flags))))

;;; Chunk state: up to 1024 bytes, compressed one 64-byte block at a time.
(defstruct (b3-chunk (:constructor %make-b3-chunk (cv counter flags)))
  cv counter flags
  (buf (make-u8v +b3-block-len+))
  (buf-len 0)
  (blocks 0))

(defun %b3-chunk-len (c) (+ (* +b3-block-len+ (b3-chunk-blocks c)) (b3-chunk-buf-len c)))

(defun %b3-chunk-start-flag (c) (if (zerop (b3-chunk-blocks c)) +b3-chunk-start+ 0))

(defun %b3-chunk-update (c data start end)
  (loop while (< start end) do
    (when (= (b3-chunk-buf-len c) +b3-block-len+)
      (setf (b3-chunk-cv c)
            (%b3-cv8 (%b3-compress (b3-chunk-cv c)
                                   (%b3-words-of (b3-chunk-buf c) 0 +b3-block-len+ 16)
                                   (b3-chunk-counter c) +b3-block-len+
                                   (logior (b3-chunk-flags c) (%b3-chunk-start-flag c)))))
      (incf (b3-chunk-blocks c))
      (fill (b3-chunk-buf c) 0)
      (setf (b3-chunk-buf-len c) 0))
    (let ((take (min (- +b3-block-len+ (b3-chunk-buf-len c)) (- end start))))
      (replace (b3-chunk-buf c) data :start1 (b3-chunk-buf-len c) :start2 start :end2 (+ start take))
      (incf (b3-chunk-buf-len c) take)
      (incf start take))))

(defun %b3-chunk-output (c)
  (%make-b3-output (b3-chunk-cv c)
                   (%b3-words-of (b3-chunk-buf c) 0 (b3-chunk-buf-len c) 16)
                   (b3-chunk-counter c) (b3-chunk-buf-len c)
                   (logior (b3-chunk-flags c) (%b3-chunk-start-flag c) +b3-chunk-end+)))

;;; The streaming hasher.
(defstruct (blake3-state (:conc-name %b3-) (:constructor %make-blake3-state (key flags chunk)))
  key flags chunk (stack '()))

(defun %new-blake3 (key-words flags)
  (%make-blake3-state key-words flags (%make-b3-chunk (copy-seq key-words) 0 flags)))

(defun make-blake3-state (&key key)
  "A fresh streaming BLAKE3.  With KEY (32 bytes), the keyed-hash mode."
  (if key
      (progn (assert (= (length key) 32) () "BLAKE3 key must be 32 bytes")
             (%new-blake3 (%b3-words-of key 0 32 8) +b3-keyed-hash+))
      (%new-blake3 (%b3-iv) 0)))

(defun %b3-push-cv (st cv total-chunks)
  ;; Merge completed subtrees: one parent per trailing zero bit of TOTAL-CHUNKS.
  (loop while (evenp total-chunks) do
    (setf cv (%b3-output-cv (%b3-parent-output (pop (%b3-stack st)) cv (%b3-key st) (%b3-flags st)))
          total-chunks (ash total-chunks -1)))
  (push cv (%b3-stack st)))

(defun blake3-update (st data &optional (start 0) (end (length data)))
  "Absorb DATA[START, END) into the BLAKE3 state ST.  Returns ST."
  (loop while (< start end) do
    (let ((chunk (%b3-chunk st)))
      (when (= (%b3-chunk-len chunk) +b3-chunk-len+)
        (let ((total (1+ (b3-chunk-counter chunk))))
          (%b3-push-cv st (%b3-output-cv (%b3-chunk-output chunk)) total)
          (setf chunk (%make-b3-chunk (copy-seq (%b3-key st)) total (%b3-flags st))
                (%b3-chunk st) chunk)))
      (let ((take (min (- +b3-chunk-len+ (%b3-chunk-len chunk)) (- end start))))
        (%b3-chunk-update chunk data start (+ start take))
        (incf start take))))
  st)

(defun blake3-copy-state (st)
  "A new state that continues independently from ST."
  (let* ((c (%b3-chunk st))
         (chunk (%make-b3-chunk (copy-seq (b3-chunk-cv c)) (b3-chunk-counter c) (b3-chunk-flags c))))
    (setf (b3-chunk-buf chunk) (copy-seq (b3-chunk-buf c))
          (b3-chunk-buf-len chunk) (b3-chunk-buf-len c)
          (b3-chunk-blocks chunk) (b3-chunk-blocks c))
    (let ((new (%make-blake3-state (copy-seq (%b3-key st)) (%b3-flags st) chunk)))
      (setf (%b3-stack new) (mapcar #'copy-seq (%b3-stack st)))
      new)))

(defun blake3-final (st &optional (nbytes 32))
  "NBYTES of BLAKE3 output (any length: BLAKE3 is an XOF).  ST is not modified,
   so it can keep absorbing afterwards."
  (let ((o (%b3-chunk-output (%b3-chunk st))))
    (dolist (left (%b3-stack st))      ; the stack top is the most recent subtree
      (setf o (%b3-parent-output left (%b3-output-cv o) (%b3-key st) (%b3-flags st))))
    (let ((out (make-u8v nbytes)))
      (loop for counter from 0
            for done from 0 by 64
            while (< done nbytes)
            do (let ((words (%b3-compress (b3-output-cv o) (b3-output-block o) counter
                                          (b3-output-block-len o)
                                          (logior (b3-output-flags o) +b3-root+))))
                 (loop for i from 0 below (min 64 (- nbytes done))
                       do (setf (aref out (+ done i))
                                (ldb (byte 8 (* 8 (mod i 4))) (aref words (floor i 4)))))))
      out)))

(defun blake3 (msg &key (nbytes 32) key)
  "BLAKE3 of the byte vector MSG: NBYTES (default 32) of output.  With KEY
   (32 bytes), the keyed hash (a MAC / PRF)."
  (blake3-final (blake3-update (make-blake3-state :key key) msg) nbytes))

(defun blake3-derive-key (context material &key (nbytes 32))
  "BLAKE3's key derivation mode: NBYTES derived from MATERIAL (bytes) under the
   application CONTEXT string, which should be hardcoded, globally unique and
   application-specific."
  (let* ((cst (blake3-update (%new-blake3 (%b3-iv) +b3-derive-key-context+)
                             (ascii->bytes context)))
         (context-key (%b3-words-of (blake3-final cst 32) 0 32 8)))
    (blake3-final (blake3-update (%new-blake3 context-key +b3-derive-key-material+) material)
                  nbytes)))
