;;;; sqisign/fp.lisp — GF(p) and GF(p^2) = GF(p)[i]/(i^2 + 1) for p = 3*2^324 - 1.
;;;;
;;;; Mirrors sqisign-verify's Fp / Fp2 surface (fp/fp.rs, fp/fp2.rs).  The Rust
;;;; backend keeps lazily-reduced Montgomery limbs, but every value that leaves
;;;; it (encodings, comparisons, square-root choices) depends only on the
;;;; residue, so plain residues in [0, p) give the same results.

(in-package #:natrium.sqisign)

(defconstant +p+ (1- (* 3 (expt 2 324))))
(defconstant +fp-bytes+ 41)

(declaim (inline fp-add fp-sub fp-neg fp-mul fp-sqr))
(defun fp-add (a b) (mod (+ a b) +p+))
(defun fp-sub (a b) (mod (- a b) +p+))
(defun fp-neg (a) (mod (- a) +p+))
(defun fp-mul (a b) (mod (* a b) +p+))
(defun fp-sqr (a) (mod (* a a) +p+))
(defun fp-mul-small (a v) (mod (* a v) +p+))

(defun fp-inv (a)
  "1/A mod p, and 0 for A = 0 (as the Rust backend)."
  (if (zerop a)
      0
      ;; extended Euclid: same residue as a^(p-2), much cheaper on bignums
      (let ((r0 +p+) (r1 a) (s0 0) (s1 1))
        (loop until (zerop r1)
              do (let ((q (floor r0 r1)))
                   (psetf r0 r1 r1 (- r0 (* q r1))
                          s0 s1 s1 (- s0 (* q s1)))))
        (mod s0 +p+))))

(defun fp-exp3div4 (a) (mod-expt a (/ (- +p+ 3) 4)))
(defun fp-sqrt (a) "A root of A (A^((p+1)/4)); meaningful when A is a square." (mod-expt a (/ (1+ +p+) 4)))
(defun fp-square-p (a) "True if A is a square or zero." (/= (mod-expt a (/ (1- +p+) 2)) (1- +p+)))
(defun fp-half (a) (fp-mul a (fp-inv 2)))
(defun fp-div3 (a) (fp-mul a (fp-inv 3)))

(defun mod-expt (base e)
  "BASE^E mod p, square-and-multiply (variable time)."
  (let ((result 1) (b (mod base +p+)))
    (loop while (plusp e)
          do (when (oddp e) (setf result (mod (* result b) +p+)))
             (setf e (ash e -1))
             (when (plusp e) (setf b (mod (* b b) +p+))))
    result))

(defun le-bytes->integer (bytes &optional (start 0) (end (length bytes)))
  (let ((v 0))
    (loop for i from (1- end) downto start do (setf v (logior (ash v 8) (aref bytes i))))
    v))

(defun integer->le-bytes (v n)
  (let ((out (make-array n :element-type '(unsigned-byte 8))))
    (dotimes (i n out) (setf (aref out i) (ldb (byte 8 (* 8 i)) v)))))

(defun fp-encode (a) "Canonical 41-byte little-endian encoding." (integer->le-bytes a +fp-bytes+))

(defun fp-decode (bytes)
  "The element encoded by 41 canonical BYTES, or NIL if not in [0, p) or the length is wrong."
  (when (= (length bytes) +fp-bytes+)
    (let ((v (le-bytes->integer bytes)))
      (when (< v +p+) v))))

(defun fp-decode-reduce (bytes) "Little-endian BYTES of any length, reduced mod p." (mod (le-bytes->integer bytes) +p+))

;;; --- GF(p^2) ----------------------------------------------------------------

(defstruct (fp2 (:constructor make-fp2 (re im)))
  (re 0 :type integer :read-only t)
  (im 0 :type integer :read-only t))

(defun fp2-zero () (make-fp2 0 0))
(defun fp2-one () (make-fp2 1 0))
(defun fp2-i () (make-fp2 0 1))
(defun fp2-from-small (v) (make-fp2 (mod v +p+) 0))
(defun fp2-zero-p (a) (and (zerop (fp2-re a)) (zerop (fp2-im a))))
(defun fp2-one-p (a) (and (= 1 (fp2-re a)) (zerop (fp2-im a))))
(defun fp2= (a b) (and (= (fp2-re a) (fp2-re b)) (= (fp2-im a) (fp2-im b))))

(defun fp2-add (a b) (make-fp2 (fp-add (fp2-re a) (fp2-re b)) (fp-add (fp2-im a) (fp2-im b))))
(defun fp2-add-one (a) (make-fp2 (fp-add (fp2-re a) 1) (fp2-im a)))
(defun fp2-sub (a b) (make-fp2 (fp-sub (fp2-re a) (fp2-re b)) (fp-sub (fp2-im a) (fp2-im b))))
(defun fp2-neg (a) (make-fp2 (fp-neg (fp2-re a)) (fp-neg (fp2-im a))))
(defun fp2-mul (a b)
  (let ((ar (fp2-re a)) (ai (fp2-im a)) (br (fp2-re b)) (bi (fp2-im b)))
    (make-fp2 (mod (- (* ar br) (* ai bi)) +p+) (mod (+ (* ar bi) (* ai br)) +p+))))
(defun fp2-sqr (a) (fp2-mul a a))
(defun fp2-mul-small (a v) (make-fp2 (fp-mul-small (fp2-re a) v) (fp-mul-small (fp2-im a) v)))
(defun fp2-half (a) (make-fp2 (fp-half (fp2-re a)) (fp-half (fp2-im a))))
(defun fp2-conjugate (a) (make-fp2 (fp2-re a) (fp-neg (fp2-im a))))

(defun fp2-inv (a)
  "(a + bi)^-1 = (a - bi) / (a^2 + b^2); zero for zero."
  (let ((n (fp-inv (fp-add (fp-sqr (fp2-re a)) (fp-sqr (fp2-im a))))))
    (make-fp2 (fp-mul (fp2-re a) n) (fp-neg (fp-mul (fp2-im a) n)))))

(defun fp2-square-p (a) (fp-square-p (fp-add (fp-sqr (fp2-re a)) (fp-sqr (fp2-im a)))))

(defun fp2-sqrt (a)
  "The square root the round-3 reference picks (Aardal et al., ePrint 2024/1563),
   step for step as fp2.rs: no sign normalisation.  Meaningful when A is a square."
  (let* ((re (fp2-re a)) (im (fp2-im a))
         (x0 (fp-sqrt (fp-add (fp-sqr re) (fp-sqr im)))))
    (when (zerop im) (setf x0 re))
    (setf x0 (fp-add x0 re))
    (let* ((t0 (fp-add x0 x0))
           (x1 (fp-exp3div4 t0)))
      (setf x0 (fp-mul x0 x1)
            x1 (fp-mul x1 im))
      (let ((t1 (fp-sqr (fp-add x0 x0))))
        (if (zerop (fp-sub t0 t1))
            (make-fp2 x0 x1)
            (make-fp2 x1 (fp-neg x0)))))))

(defun fp2-sqrt-canonical-even (a)
  "The round-2 reference's root: FP2-SQRT negated so the real part is even when
   non-zero, else the imaginary part is even."
  (let* ((s (fp2-sqrt a))
         (negate (or (oddp (fp2-re s)) (and (zerop (fp2-re s)) (oddp (fp2-im s))))))
    (if negate (fp2-neg s) s)))

(defun fp2-mul-by-i (a ctl)
  "i*A when CTL is true, -i*A when false (the reference's fp2_mul_by_i)."
  (if ctl
      (make-fp2 (fp-neg (fp2-im a)) (fp2-re a))
      (make-fp2 (fp2-im a) (fp-neg (fp2-re a)))))

(defun fp2< (a b)
  "The reference's fp2_less_than: compare encode(re) || encode(im) as one
   little-endian integer, so the imaginary part is the most significant."
  (or (< (fp2-im a) (fp2-im b))
      (and (= (fp2-im a) (fp2-im b)) (< (fp2-re a) (fp2-re b)))))

(defun fp2-sqrt-verify (a)
  "(values (FP2-SQRT A) square-p), square-p checked by squaring back."
  (let ((s (fp2-sqrt a)))
    (values s (fp2= (fp2-sqr s) a))))

(defun fp2-batched-inv (xs)
  "A fresh list of the inverses of the list XS, with one inversion (Montgomery's trick)."
  (when xs
    (let* ((prefix (let ((acc nil) (run nil))
                     (dolist (x xs (nreverse acc))
                       (setf run (if run (fp2-mul run x) x))
                       (push run acc))))
           (inv (fp2-inv (car (last prefix))))
           (out '()))
      (loop for x in (reverse xs)
            for before in (reverse (cons nil (butlast prefix)))
            do (push (if before (fp2-mul inv before) inv) out)
               (setf inv (fp2-mul inv x)))
      out)))

(defun fp2-pow (a e)
  "A^E for a non-negative integer E (variable time; public exponents only)."
  (let ((out (fp2-one)) (acc a))
    (loop while (plusp e)
          do (when (oddp e) (setf out (fp2-mul out acc)))
             (setf acc (fp2-sqr acc) e (ash e -1)))
    out))

(defun fp2-encode (a)
  (let ((out (make-array (* 2 +fp-bytes+) :element-type '(unsigned-byte 8))))
    (replace out (fp-encode (fp2-re a)))
    (replace out (fp-encode (fp2-im a)) :start1 +fp-bytes+)
    out))

(defun fp2-decode (bytes)
  (when (= (length bytes) (* 2 +fp-bytes+))
    (let ((re (fp-decode (subseq bytes 0 +fp-bytes+)))
          (im (fp-decode (subseq bytes +fp-bytes+))))
      (when (and re im) (make-fp2 re im)))))
