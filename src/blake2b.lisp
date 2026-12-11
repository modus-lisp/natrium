;;;; blake2b.lisp — BLAKE2b (RFC 7693): digests of 1..64 bytes, optionally keyed,
;;;; streaming.  Pure Common Lisp, no dependencies.  Argon2 (argon2.lisp) is built
;;;; on it.
;;;;
;;;; 64-bit lanes, like sha512.lisp: (unsigned-byte 64) words with every sum
;;;; masked, so SBCL keeps them in machine words.  On a Lisp whose fixnums are
;;;; narrower than 64 bits (modus) the words are bignums: correct, but slow.
;;;;
;;;; The key, when given, is copied into the first block buffer, which is wiped as
;;;; the block is compressed; the chaining value is NOT wiped.

(in-package #:natrium)

(declaim (type (simple-array u64 (8)) +blake2b-iv+))
(defparameter +blake2b-iv+
  (make-array 8 :element-type 'u64 :initial-contents
              '(#x6a09e667f3bcc908 #xbb67ae8584caa73b #x3c6ef372fe94f82b #xa54ff53a5f1d36f1
                #x510e527fade682d1 #x9b05688c2b3e6c1f #x1f83d9abfb41bd6b #x5be0cd19137e2179)))

(declaim (type (simple-array (unsigned-byte 8) (192)) +blake2b-sigma+))
(defparameter +blake2b-sigma+
  (make-array 192 :element-type '(unsigned-byte 8) :initial-contents
              '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15
                14 10 4 8 9 15 13 6 1 12 0 2 11 7 5 3
                11 8 12 0 5 2 15 13 10 14 3 6 7 1 9 4
                7 9 3 1 13 12 11 14 2 6 5 10 4 0 15 8
                9 0 5 7 2 4 10 15 14 1 11 12 6 8 3 13
                2 12 6 10 0 11 8 3 4 13 7 5 15 14 1 9
                12 5 1 15 14 13 4 10 0 7 6 3 9 2 8 11
                13 11 7 14 12 1 3 9 5 0 15 4 8 6 2 10
                6 15 14 9 11 3 0 8 12 2 13 7 1 4 10 5
                10 2 8 4 7 6 1 5 15 11 9 14 3 12 13 0
                0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15
                14 10 4 8 9 15 13 6 1 12 0 2 11 7 5 3)))

(defmacro %u64+ (&rest xs)
  `(ldb (byte 64 0) (+ ,@xs)))

(declaim (inline %ror64))
(defun %ror64 (x n)
  (declare (type u64 x) (type (integer 1 63) n))
  (logior (ash x (- n)) (ldb (byte 64 0) (ash x (- 64 n)))))

(defun %blake2b-compress (h block offset counter last)
  "Compress the 128 bytes BLOCK[OFFSET, OFFSET+128) into H (8 words).  COUNTER is
the byte count so far including this block; LAST marks the final block."
  (declare (type (simple-array u64 (8)) h) (type u8v block) (type fixnum offset)
           (optimize speed))
  (let ((v (make-array 16 :element-type 'u64))
        (m (make-array 16 :element-type 'u64)))
    (dotimes (i 16)
      (let ((w 0))
        (declare (type u64 w))
        (loop for k from 7 downto 0
              do (setf w (logior (ldb (byte 64 0) (ash w 8)) (aref block (+ offset (* 8 i) k)))))
        (setf (aref m i) w)))
    (replace v h)
    (replace v +blake2b-iv+ :start1 8)
    (setf (aref v 12) (logxor (aref v 12) (ldb (byte 64 0) counter))
          (aref v 13) (logxor (aref v 13) (ldb (byte 64 64) counter)))
    (when last (setf (aref v 14) (logxor (aref v 14) #xffffffffffffffff)))
    (macrolet ((g (a b c d x y)
                 `(setf (aref v ,a) (%u64+ (aref v ,a) (aref v ,b) ,x)
                        (aref v ,d) (%ror64 (logxor (aref v ,d) (aref v ,a)) 32)
                        (aref v ,c) (%u64+ (aref v ,c) (aref v ,d))
                        (aref v ,b) (%ror64 (logxor (aref v ,b) (aref v ,c)) 24)
                        (aref v ,a) (%u64+ (aref v ,a) (aref v ,b) ,y)
                        (aref v ,d) (%ror64 (logxor (aref v ,d) (aref v ,a)) 16)
                        (aref v ,c) (%u64+ (aref v ,c) (aref v ,d))
                        (aref v ,b) (%ror64 (logxor (aref v ,b) (aref v ,c)) 63))))
      (dotimes (r 12)
        (let ((s (* r 16)))
          (declare (type fixnum s))
          (flet ((mx (k) (aref m (aref +blake2b-sigma+ (+ s k)))))
            (declare (inline mx))
            (g 0 4 8 12 (mx 0) (mx 1))
            (g 1 5 9 13 (mx 2) (mx 3))
            (g 2 6 10 14 (mx 4) (mx 5))
            (g 3 7 11 15 (mx 6) (mx 7))
            (g 0 5 10 15 (mx 8) (mx 9))
            (g 1 6 11 12 (mx 10) (mx 11))
            (g 2 7 8 13 (mx 12) (mx 13))
            (g 3 4 9 14 (mx 14) (mx 15))))))
    (dotimes (i 8)
      (setf (aref h i) (logxor (aref h i) (aref v i) (aref v (+ i 8)))))
    (fill m 0)
    h))

(defstruct (blake2b-state (:constructor %make-blake2b-state) (:copier nil))
  (h (make-array 8 :element-type 'u64) :type (simple-array u64 (8)))
  (buf (make-u8v 128) :type u8v)
  (fill 0 :type fixnum)
  (counter 0 :type integer)
  (size 64 :type (integer 1 64)))

(defun make-blake2b-state (&key (size 64) key)
  "A streaming BLAKE2b state for a SIZE-byte (1..64) digest, keyed by KEY (0..64
bytes) when given."
  (check-type size (integer 1 64))
  (let ((klen (if key (length key) 0)))
    (unless (<= klen 64) (error "BLAKE2b key must be at most 64 bytes, got ~d" klen))
    (let ((st (%make-blake2b-state :size size)))
      (replace (blake2b-state-h st) +blake2b-iv+)
      (setf (aref (blake2b-state-h st) 0)
            (logxor (aref (blake2b-state-h st) 0) #x01010000 (ash klen 8) size))
      (when (plusp klen)
        (replace (blake2b-state-buf st) key)
        (setf (blake2b-state-fill st) 128))
      st)))

(defun blake2b-update (state data &key (start 0) (end (length data)))
  "Absorb DATA[START, END) into STATE.  Returns STATE."
  (let ((buf (blake2b-state-buf state)))
    (loop while (< start end)
          do (when (= (blake2b-state-fill state) 128)
               ;; a full buffer is compressed only once more input follows: the
               ;; final block must go through BLAKE2B-FINAL with the last flag
               (incf (blake2b-state-counter state) 128)
               (%blake2b-compress (blake2b-state-h state) buf 0 (blake2b-state-counter state) nil)
               (fill buf 0)
               (setf (blake2b-state-fill state) 0))
             (let ((n (min (- 128 (blake2b-state-fill state)) (- end start))))
               (replace buf data :start1 (blake2b-state-fill state) :start2 start :end2 (+ start n))
               (incf (blake2b-state-fill state) n)
               (incf start n)))
    state))

(defun blake2b-final (state)
  "The digest of everything absorbed, as a fresh byte vector of the state's size.
Finalizing consumes STATE; copy it first to keep absorbing."
  (let ((buf (blake2b-state-buf state)))
    (incf (blake2b-state-counter state) (blake2b-state-fill state))
    (fill buf 0 :start (blake2b-state-fill state))
    (%blake2b-compress (blake2b-state-h state) buf 0 (blake2b-state-counter state) t)
    (fill buf 0)
    (let ((out (make-u8v (blake2b-state-size state)))
          (h (blake2b-state-h state)))
      (dotimes (i (length out) out)
        (setf (aref out i) (ldb (byte 8 (* 8 (mod i 8))) (aref h (floor i 8))))))))

(defun blake2b-copy-state (state)
  (%make-blake2b-state :h (copy-seq (blake2b-state-h state))
                       :buf (copy-seq (blake2b-state-buf state))
                       :fill (blake2b-state-fill state)
                       :counter (blake2b-state-counter state)
                       :size (blake2b-state-size state)))

(defun blake2b (data &key (size 64) key)
  "BLAKE2b-SIZE of DATA (bytes), keyed by KEY when given."
  (blake2b-final (blake2b-update (make-blake2b-state :size size :key key) data)))
