;;;; sha256.lisp — SHA-256 (FIPS 180-4), pure Common Lisp, no dependencies.
;;;;
;;;; Operates on (unsigned-byte 8) vectors; returns a fresh 32-byte big-endian
;;;; digest.  Ported from secp256k1-fast (kept independent — natrium does not
;;;; depend on that library; both stay self-contained).  This is the portable
;;;; reference; a native build may override with a hardware-accelerated version.

(in-package #:natrium)

(deftype u32 () '(unsigned-byte 32))

(declaim (type (simple-array u32 (64)) +sha256-k+))
(defparameter +sha256-k+
  (make-array 64 :element-type 'u32 :initial-contents
   '(#x428a2f98 #x71374491 #xb5c0fbcf #xe9b5dba5 #x3956c25b #x59f111f1 #x923f82a4 #xab1c5ed5
     #xd807aa98 #x12835b01 #x243185be #x550c7dc3 #x72be5d74 #x80deb1fe #x9bdc06a7 #xc19bf174
     #xe49b69c1 #xefbe4786 #x0fc19dc6 #x240ca1cc #x2de92c6f #x4a7484aa #x5cb0a9dc #x76f988da
     #x983e5152 #xa831c66d #xb00327c8 #xbf597fc7 #xc6e00bf3 #xd5a79147 #x06ca6351 #x14292967
     #x27b70a85 #x2e1b2138 #x4d2c6dfc #x53380d13 #x650a7354 #x766a0abb #x81c2c92e #x92722c85
     #xa2bfe8a1 #xa81a664b #xc24b8b70 #xc76c51a3 #xd192e819 #xd6990624 #xf40e3585 #x106aa070
     #x19a4c116 #x1e376c08 #x2748774c #x34b0bcb5 #x391c0cb3 #x4ed8aa4a #x5b9cca4f #x682e6ff3
     #x748f82ee #x78a5636f #x84c87814 #x8cc70208 #x90befffa #xa4506ceb #xbef9a3f7 #xc67178f2)))

;;; --- streaming -----------------------------------------------------------
;;; A context is three fixed buffers from the FIXED pool -- the state H, the message
;;; schedule W and the block buffer -- so hashing a secret leaves nothing on the moving
;;; heap: the message is read in place (never copied for padding), and the buffers are
;;; wiped when WITH-SHA256 exits, however it exits.

;;; H and W hold one fixnum per 32-bit word, or (:MODUS-LIMB26, see limb16.lisp) two
;;; 16-bit limbs per word, where a u32 is not a fixnum.
(defconstant +sha256-h-len+ #-modus-limb26 8 #+modus-limb26 16)
(defconstant +sha256-w-len+ #-modus-limb26 64 #+modus-limb26 128)

(defstruct (sha256-ctx (:constructor %make-sha256-ctx (h w buf)))
  (h nil :type (simple-array fixnum (*)))
  (w nil :type (simple-array fixnum (*)))
  (buf nil :type (simple-array (unsigned-byte 8) (64)))
  (buflen 0 :type fixnum)
  (total 0 :type integer))

(defparameter +sha256-init+ '(#x6a09e667 #xbb67ae85 #x3c6ef372 #xa54ff53a
                               #x510e527f #x9b05688c #x1f83d9ab #x5be0cd19))

#+modus-limb26
(defvar *%sha256-init-l16* (%l16-table +sha256-init+ 2) "+SHA256-INIT+ as limbs, split once at load.")

(defun sha256-init (ctx)
  #-modus-limb26 (replace (sha256-ctx-h ctx) +sha256-init+)
  #+modus-limb26 (replace (sha256-ctx-h ctx) *%sha256-init-l16*)
  (setf (sha256-ctx-buflen ctx) 0 (sha256-ctx-total ctx) 0)
  ctx)

(defmacro with-sha256 ((ctx) &body body)
  "Bind CTX to an initialised SHA-256 context over fixed scratch for BODY."
  (let ((h (gensym "H")) (w (gensym "W")) (b (gensym "B")))
    `(gossamer:with-fixed-scratch ((,h :fixnums ,+sha256-h-len+) (,w :fixnums ,+sha256-w-len+) (,b :octets 64))
       (let ((,ctx (sha256-init (%make-sha256-ctx ,h ,w ,b))))
         ,@body))))

(defmacro %u32+ (&rest xs) `(ldb (byte 32 0) (+ ,@xs)))
#+sbcl (eval-when (:compile-toplevel :load-toplevel :execute) (require :sb-rotate-byte))
(defmacro %rotr32 (x n)
  #+sbcl `(sb-rotate-byte:rotate-byte ,(- 32 n) (byte 32 0) ,x)        ; one ROL on SBCL
  #-sbcl `(logior (ash ,x ,(- n)) (ldb (byte 32 0) (ash ,x ,(- 32 n)))))

;;; The compression function in beacon's shape (src/hash.lisp there), which was the
;;; fastest of the org's five on SBCL: 75 MB/s against 35 for the one it replaced.
;;; Every intermediate is declared u32 and the sums wrap with LDB, so SBCL keeps it all
;;; in machine words.  H and W stay natrium's fixed-pool fixnum vectors.
;;; A context on the ordinary heap, for PUBLIC data that is hashed often enough for its
;;; allocation to matter, or whose state is reused: a relay's BIP340 challenge hash starts
;;; with the same 64-byte block for every event, so that block is compressed once and the
;;; state copied per event.  Secrets go through WITH-SHA256 instead.
(defun make-sha256-state ()
  "A fresh SHA-256 context on the heap, initialised.  For public data only."
  (sha256-init (%make-sha256-ctx (make-array +sha256-h-len+ :element-type 'fixnum :initial-element 0)
                                 (make-array +sha256-w-len+ :element-type 'fixnum :initial-element 0)
                                 (make-array 64 :element-type '(unsigned-byte 8) :initial-element 0))))

(defun sha256-copy-state (from to)
  "Make TO continue from FROM's state (a midstate), and return TO."
  (replace (sha256-ctx-h to) (sha256-ctx-h from))
  (replace (sha256-ctx-buf to) (sha256-ctx-buf from))
  (setf (sha256-ctx-buflen to) (sha256-ctx-buflen from)
        (sha256-ctx-total to) (sha256-ctx-total from))
  to)

(defun %sha256-block (h w data off)
  "Compress the 64-byte block DATA[OFF, OFF+64) into H, using W as the schedule."
  (declare (type (simple-array fixnum (8)) h) (type (simple-array fixnum (64)) w)
           (type (simple-array (unsigned-byte 8) (*)) data) (type fixnum off)
           (optimize (speed 3) (safety 0) (debug 0)))
  (let ((k +sha256-k+))
    (dotimes (i 16)
      (let ((j (+ off (* 4 i))))
        (declare (type fixnum j))
        (setf (aref w i) (logior (ash (aref data j) 24) (ash (aref data (+ j 1)) 16)
                                 (ash (aref data (+ j 2)) 8) (aref data (+ j 3))))))
    (loop for i of-type fixnum from 16 below 64 do
      (let* ((w15 (aref w (- i 15))) (w2 (aref w (- i 2)))
             (s0 (logxor (%rotr32 w15 7) (%rotr32 w15 18) (ash w15 -3)))
             (s1 (logxor (%rotr32 w2 17) (%rotr32 w2 19) (ash w2 -10)))
             (w16 (aref w (- i 16))) (w7 (aref w (- i 7))))
        (declare (type u32 w15 w2 s0 s1 w16 w7))
        (setf (aref w i) (%u32+ w16 s0 w7 s1))))
    (let ((a (aref h 0)) (b (aref h 1)) (c (aref h 2)) (d (aref h 3))
          (e (aref h 4)) (f (aref h 5)) (g (aref h 6)) (hh (aref h 7)))
      (declare (type u32 a b c d e f g hh))
      (dotimes (i 64)
        (let* ((wi (aref w i))
               (s1 (logxor (%rotr32 e 6) (%rotr32 e 11) (%rotr32 e 25)))
               (ch (logxor (logand e f) (logand (logxor e #xffffffff) g)))
               (t1 (%u32+ hh s1 ch (aref k i) wi))
               (s0 (logxor (%rotr32 a 2) (%rotr32 a 13) (%rotr32 a 22)))
               (maj (logxor (logand a b) (logand a c) (logand b c)))
               (t2 (%u32+ s0 maj)))
          (declare (type u32 wi s1 ch t1 s0 maj t2))
          (setf hh g g f f e e (%u32+ d t1) d c c b b a a (%u32+ t1 t2))))
      (macrolet ((acc (i v) `(setf (aref h ,i) (%u32+ (the u32 (aref h ,i)) ,v))))
        (acc 0 a) (acc 1 b) (acc 2 c) (acc 3 d) (acc 4 e) (acc 5 f) (acc 6 g) (acc 7 hh))))
  nil)

;;; :MODUS-LIMB26: the same rounds on 16-bit limbs (limb16.lisp); replaces the above.
#+modus-limb26
(progn
(defvar *%s2-k* (%l16-table +sha256-k+ 2) "+SHA256-K+ as 128 16-bit limbs.")

(defun %sha256-block (h w data off)
  "Compress DATA[OFF, OFF+64) into H (16 limbs), W the schedule (128 limbs)."
  (let ((kv *%s2-k*))
    (dotimes (i 32)
      (let ((j (+ off (* 2 i))))
        (setf (aref w i) (logior (ash (aref data j) 8) (aref data (+ j 1))))))
    (with-l16 (2 ())
      (loop for i from 16 below 64 do
        (l16-let ((x (ref w (- i 15))) (y (ref w (- i 2)))
                  (s0 (xor (rotr x 7) (rotr x 18) (shr x 3)))
                  (s1 (xor (rotr y 17) (rotr y 19) (shr y 10))))
          (:store w i (add (ref w (- i 16)) s0 (ref w (- i 7)) s1)))))
    (with-l16 (2 (a b c d e f g hh))
      (l16-let () (a (ref h 0)) (b (ref h 1)) (c (ref h 2)) (d (ref h 3))
                  (e (ref h 4)) (f (ref h 5)) (g (ref h 6)) (hh (ref h 7)))
      (dotimes (i 64)
        (l16-let ((s1 (xor (rotr e 6) (rotr e 11) (rotr e 25)))
                  (ch (xor (and e f) (and (not e) g)))
                  (t1 (add hh s1 ch (ref kv i) (ref w i)))
                  (s0 (xor (rotr a 2) (rotr a 13) (rotr a 22)))
                  (maj (xor (and a b) (and a c) (and b c)))
                  (t2 (add s0 maj)))
          (hh g) (g f) (f e) (e (add d t1)) (d c) (c b) (b a) (a (add t1 t2))))
      (l16-let () (:store h 0 (add (ref h 0) a)) (:store h 1 (add (ref h 1) b))
                  (:store h 2 (add (ref h 2) c)) (:store h 3 (add (ref h 3) d))
                  (:store h 4 (add (ref h 4) e)) (:store h 5 (add (ref h 5) f))
                  (:store h 6 (add (ref h 6) g)) (:store h 7 (add (ref h 7) hh)))))
  nil)
)

(defun sha256-update (ctx data &key (start 0) end)
  "Hash DATA[START,END) into CTX.  DATA is read in place."
  (let* ((end (or end (length data)))
         (buf (sha256-ctx-buf ctx)) (h (sha256-ctx-h ctx)) (w (sha256-ctx-w ctx))
         (simple (typep data '(simple-array (unsigned-byte 8) (*))))
         (i start))
    (incf (sha256-ctx-total ctx) (- end start))
    (loop while (< i end) do
      (cond ((and simple (zerop (sha256-ctx-buflen ctx)) (<= (+ i 64) end))
             (%sha256-block h w data i) (incf i 64))
            (t (setf (aref buf (sha256-ctx-buflen ctx)) (aref data i))
               (incf i)
               (when (= (incf (sha256-ctx-buflen ctx)) 64)
                 (%sha256-block h w buf 0)
                 (setf (sha256-ctx-buflen ctx) 0)))))
    ctx))

(defun sha256-final-into (ctx out &key (start 0))
  "Finish CTX and write the 32-byte digest into OUT at START.  Returns OUT."
  (let ((buf (sha256-ctx-buf ctx)) (h (sha256-ctx-h ctx)) (w (sha256-ctx-w ctx))
        (bitlen (* 8 (sha256-ctx-total ctx))))
    (setf (aref buf (sha256-ctx-buflen ctx)) #x80)
    (incf (sha256-ctx-buflen ctx))
    (when (> (sha256-ctx-buflen ctx) 56)
      (fill buf 0 :start (sha256-ctx-buflen ctx))
      (%sha256-block h w buf 0)
      (setf (sha256-ctx-buflen ctx) 0))
    (fill buf 0 :start (sha256-ctx-buflen ctx))
    (dotimes (i 8) (setf (aref buf (- 63 i)) (logand #xff bitlen) bitlen (ash bitlen -8)))
    (%sha256-block h w buf 0)
    #-modus-limb26
    (dotimes (i 8)
      (let ((v (aref h i)) (o (+ start (* i 4))))
        (setf (aref out o) (logand #xff (ash v -24))
              (aref out (+ o 1)) (logand #xff (ash v -16))
              (aref out (+ o 2)) (logand #xff (ash v -8))
              (aref out (+ o 3)) (logand #xff v))))
    #+modus-limb26
    (dotimes (i 16)
      (let ((v (aref h i)) (o (+ start (* i 2))))
        (setf (aref out o) (ash v -8) (aref out (+ o 1)) (logand #xff v))))
    (gossamer:wipe buf h w)
    out))

(defun sha256-into (msg out &key (start 0))
  "SHA-256 of MSG written into OUT at START (use a fixed OUT when the digest is secret)."
  (with-sha256 (c) (sha256-update c msg) (sha256-final-into c out :start start)))

(defun sha256 (msg)
  "SHA-256 of byte vector MSG → fresh 32-byte big-endian digest."
  (sha256-into msg (make-array 32 :element-type '(unsigned-byte 8))))
