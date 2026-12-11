;;;; sqisign/quat.lisp — the quaternion layer of the signing side, part 1:
;;;; vectors, matrices, algebra elements, lattices, O0 and the parameter set.
;;;;
;;;; A port of sqisign-rs 0.6.1 src/quat (mod.rs algebra.rs dim2.rs dim4.rs
;;;; lattice.rs stdorder.rs integers.rs params.rs), statement for statement:
;;;; every Ibz operation is the one Rust performs, in the same order, because
;;;; the bounds it leaves behind decide later results (random draws read
;;;; b.bound bytes, set_bound truncates).
;;;;
;;;; Value semantics.  Rust's Ibz, Vec2, Mat2x2, QuatAlgElem ... are Copy.  Here
;;;; an IBZ is treated as immutable once built: nothing in the quat layer calls
;;;; the mutating IBZ-SET-BOUND / IBZ-CSWAP on a shared object; `x.set_bound(b)`
;;;; is (SB! x b), a rebinding to a fresh copy.  So IBZ objects may be shared
;;;; freely between vectors, as the Copy values are in Rust.  Vectors (simple
;;;; vectors), matrices (2-d arrays) and the structs below are mutable
;;;; containers; Rust's `let mut y = *x` is a COPY-... call.

(in-package #:natrium.sqisign)

(export '(v2 v4 v4-zero m2 m2-zero m4-zero m4-identity
          qelem make-qelem qelem-denom qelem-coord qelem-copy qelem-set qelem-zero
          qlat make-qlat qlat-denom qlat-basis qlat-copy qlat-o0
          qideal make-qideal qideal-x qideal-y qideal-norm qideal-copy
          quat-alg quat-alg-p quat-alg-lll quat-alg-o0 make-quat-alg-level1 *quat-alg*
          lll-config))

(defmacro sb! (place bound)
  "Rust `place.set_bound(bound)` (and set_bound_ct, identical) on a Copy value."
  `(setf ,place (ibz-with-bound ,place ,bound)))

(defun zcswap (a b mask)
  "Ibz::cswap on Copy values: (values a' b')."
  (let ((a2 (ibz-copy a)) (b2 (ibz-copy b)))
    (ibz-cswap a2 b2 mask)
    (values a2 b2)))

(defmacro zcswap! (a b mask) `(setf (values ,a ,b) (zcswap ,a ,b ,mask)))

(declaim (inline zset))
(defun zset (x &optional (bits 32)) "Ibz::set(x, bits)." (ibz-set x bits))

;;; --- vectors and matrices (mod.rs, dim2.rs, dim4.rs) ---------------------------------

(defun v2 (a b) (vector a b))
(defun v4 (a b c d) (vector a b c d))
(defun v2-zero () (vector (ibz-zero) (ibz-zero)))
(defun v4-zero () (vector (ibz-zero) (ibz-zero) (ibz-zero) (ibz-zero)))
(defun v2-set (a0 a1) (vector (zset a0) (zset a1)))
(defun v4-set (c0 c1 c2 c3) (vector (zset c0) (zset c1) (zset c2) (zset c3)))

(defun m2 (a00 a01 a10 a11)
  (let ((m (make-array '(2 2))))
    (setf (aref m 0 0) a00 (aref m 0 1) a01 (aref m 1 0) a10 (aref m 1 1) a11)
    m))
(defun m2-zero () (m2 (ibz-zero) (ibz-zero) (ibz-zero) (ibz-zero)))
(defun m2-set (a00 a01 a10 a11) (m2 (zset a00) (zset a01) (zset a10) (zset a11)))
(defun m-copy (m)
  (let ((c (make-array (array-dimensions m))))
    (dotimes (i (array-total-size m) c) (setf (row-major-aref c i) (row-major-aref m i)))))
(defun m4-zero ()
  (let ((m (make-array '(4 4))))
    (dotimes (i 16 m) (setf (row-major-aref m i) (ibz-zero)))))
(defun m4-identity ()
  (let ((m (m4-zero)))
    (dotimes (i 4 m) (setf (aref m i i) (zset 1 2)))))

;; Vec2
(defun v2-add (a b) (v2 (ibz-add (svref a 0) (svref b 0)) (ibz-add (svref a 1) (svref b 1))))
(defun v2-sub (a b) (v2 (ibz-sub (svref a 0) (svref b 0)) (ibz-sub (svref a 1) (svref b 1))))
(defun v2-zero-p (a) (and (ibz-zero-p (svref a 0)) (ibz-zero-p (svref a 1))))

(defun sum-two-squares (a b) (ibz-add (ibz-mul a a) (ibz-mul b b)))

(defun rounded-div (a b)
  "round(a / b), ties away from zero (dim2.rs rounded_div)."
  (let* ((abs-b (ibz-abs b))
         (sa (if (ibz-positive-p a) 1 -1))
         (sb (if (ibz-positive-p b) 1 -1))
         (sign-q (zset (* sa sb) 2)))
    (multiple-value-bind (q r) (ibz-div a b)
      (let* ((r2 (ibz-abs r))
             (r2 (ibz-add r2 r2))
             (sign-neg (ibz< sign-q (ibz-zero)))
             (adj (zset (* (if sign-neg -1 1) (if (ibz> r2 abs-b) 1 0)) 2)))
        (ibz-add q adj)))))

(defun gaussian-mul (a b)
  (let ((r (ibz-mul (ibz-add (svref a 0) (svref a 1)) (svref b 0)))
        (s (ibz-mul (ibz-sub (svref a 0) (svref a 1)) (svref b 1)))
        (tt (ibz-mul (ibz-add (svref b 0) (svref b 1)) (svref a 1))))
    (v2 (ibz-sub r tt) (ibz-add tt s))))

(defun gaussian-unit-p (a) (ibz-one-p (sum-two-squares (svref a 0) (svref a 1))))

(defun gaussian-euclidean-division (a b)
  "(values q r) with a = q b + r, N(r) < N(b)."
  (let* ((n (sum-two-squares (svref b 0) (svref b 1)))
         (tmp-q (copy-seq b)))
    (setf (svref tmp-q 1) (ibz-neg (svref tmp-q 1)))
    (setf tmp-q (gaussian-mul tmp-q a))
    (setf (svref tmp-q 1) (rounded-div (svref tmp-q 1) n))
    (setf (svref tmp-q 0) (rounded-div (svref tmp-q 0) n))
    (let* ((prod (gaussian-mul tmp-q b))
           (tmp-r (v2-sub a prod))
           (max-a (ibz-get-bound (svref a 1))))
      (when (> (ibz-get-bound (svref a 0)) max-a) (setf max-a (ibz-get-bound (svref a 0))))
      (sb! (svref tmp-r 0) (ibz-get-bound (svref b 0)))
      (sb! (svref tmp-r 1) (ibz-get-bound (svref b 1)))
      (sb! (svref tmp-q 0) max-a)
      (sb! (svref tmp-q 1) max-a)
      (values tmp-q tmp-r))))

(defun gaussian-gcd (a b)
  (let (q r)
    (if (v2-zero-p a)
        (setf q (copy-seq b) r (copy-seq a))
        (setf q (copy-seq a) r (copy-seq b)))
    (loop until (v2-zero-p r)
          do (multiple-value-bind (qq rem) (gaussian-euclidean-division q r)
               (declare (ignore qq))
               (setf q rem)
               (rotatef q r)))
    q))

;; Mat2x2
(defun m2-det-from (a11 a12 a21 a22) (ibz-sub (ibz-mul a11 a22) (ibz-mul a12 a21)))

(defun m2-eval (m v)
  (v2 (ibz-add (ibz-mul (aref m 0 0) (svref v 0)) (ibz-mul (aref m 0 1) (svref v 1)))
      (ibz-add (ibz-mul (aref m 1 0) (svref v 0)) (ibz-mul (aref m 1 1) (svref v 1)))))

(defun m2-mul (a b)
  (let ((sums (m2-zero)))
    (dotimes (i 2 sums)
      (dotimes (j 2)
        (dotimes (k 2)
          (setf (aref sums i j) (ibz-add (aref sums i j) (ibz-mul (aref a i k) (aref b k j)))))))))

(defun m2-inv-with-det-as-denom (m)
  "(values det adjugate-or-NIL)."
  (let ((det (ibz-sub (ibz-mul (aref m 0 0) (aref m 1 1)) (ibz-mul (aref m 0 1) (aref m 1 0)))))
    (if (ibz-zero-p det)
        (values det nil)
        (values det (m2 (aref m 1 1) (ibz-neg (aref m 0 1)) (ibz-neg (aref m 1 0)) (aref m 0 0))))))

(defun m2-mul-mod (a b m)
  (let ((sums (m2-zero)))
    (dotimes (i 2 sums)
      (dotimes (j 2)
        (dotimes (k 2)
          (setf (aref sums i j)
                (ibz-modulo (ibz-add (aref sums i j) (ibz-mul (aref a i k) (aref b k j))) m)))))))

(defun m2-inv-mod (mat m)
  "(values inverse ok): the inverse modulo M, or the zero matrix and NIL."
  (let ((det (ibz-modulo (ibz-mul (aref mat 0 0) (aref mat 1 1)) m)))
    (setf det (ibz-modulo (ibz-sub det (ibz-mul (aref mat 0 1) (aref mat 1 0))) m))
    (let* ((inv (ibz-invmod det m))
           (ok (and inv t))
           (det (ibz-mul (or inv (ibz-zero)) (zset (if ok 1 0) 2)))
           (out (m2 (aref mat 1 1) (ibz-neg (aref mat 0 1)) (ibz-neg (aref mat 1 0)) (aref mat 0 0))))
      (dotimes (r 2)
        (dotimes (c 2)
          (setf (aref out r c) (ibz-modulo (ibz-mul (aref out r c) det) m))))
      (values out ok))))

(defun m2-normalize (mat e)
  "NormalizeMatrix, in place on the 2x2 array MAT."
  (let ((tmp (ibz-mul-2exp (ibz-one) (1- e))))
    (dotimes (i 2)
      (dotimes (j 2)
        (unless (ibz-zero-p (aref mat i j))
          (let ((r (ibz-cmp (aref mat i j) tmp)))
            (when (< r 0) (return-from m2-normalize mat))
            (when (> r 0)
              (setf tmp (ibz-mul-2exp tmp 1))
              (dotimes (k 2)
                (dotimes (l 2)
                  (setf (aref mat k l) (ibz-sub tmp (aref mat k l)))))
              (return-from m2-normalize mat))))))
    mat))

;; Vec4
(defun v4-add (a b) (map 'simple-vector #'ibz-add a b))
(defun v4-sub (a b) (map 'simple-vector #'ibz-sub a b))
(defun v4-zero-p (a) (every #'ibz-zero-p a))
(defun v4-content (a)
  (let ((c (ibz-gcd (svref a 0) (svref a 1))))
    (setf c (ibz-gcd (svref a 2) c))
    (ibz-gcd (svref a 3) c)))
(defun v4-scalar-mul (a s) (map 'simple-vector (lambda (x) (ibz-mul x s)) a))
(defun v4-scalar-div (a s)
  "(values a/s exact): truncating division of every coordinate."
  (let ((exact t) (out (copy-seq a)))
    (dotimes (i 4)
      (multiple-value-bind (q r) (ibz-div (svref out i) s)
        (setf (svref out i) q exact (and exact (ibz-zero-p r)))))
    (values out exact)))

;; Mat4x4
(defun m4-mul (a b)
  (let ((m (m4-zero)))
    (dotimes (i 4 m)
      (dotimes (j 4)
        (dotimes (k 4)
          (setf (aref m i j) (ibz-add (aref m i j) (ibz-mul (aref a i k) (aref b k j)))))))))
(defun m4-transpose (a)
  (let ((m (m4-zero))) (dotimes (i 4 m) (dotimes (j 4) (setf (aref m i j) (aref a j i))))))
(defun m4-scalar-mul (a s)
  (let ((m (m-copy a))) (dotimes (i 4 m) (dotimes (j 4) (setf (aref m i j) (ibz-mul (aref a i j) s))))))
(defun m4-gcd (a)
  (let ((d (aref a 0 0)))
    (dotimes (i 4 d) (dotimes (j 4) (setf d (ibz-gcd d (aref a i j)))))))
(defun m4-scalar-div (a s)
  (let ((m (m-copy a)) (exact t))
    (dotimes (i 4)
      (dotimes (j 4)
        (multiple-value-bind (q r) (ibz-div (aref a i j) s)
          (setf (aref m i j) q exact (and exact (ibz-zero-p r))))))
    (values m exact)))
(defun m4-eval (a v)
  (let ((s (v4-zero)))
    (dotimes (i 4 s)
      (dotimes (j 4) (setf (svref s i) (ibz-add (svref s i) (ibz-mul (aref a i j) (svref v j))))))))
(defun m4-eval-t (a v)
  (let ((s (v4-zero)))
    (dotimes (i 4 s)
      (dotimes (j 4) (setf (svref s i) (ibz-add (svref s i) (ibz-mul (aref a j i) (svref v j))))))))
(defun m4-triangular-p (a)
  (and (ibz-zero-p (aref a 1 0)) (ibz-zero-p (aref a 2 0)) (ibz-zero-p (aref a 2 1))
       (ibz-zero-p (aref a 3 0)) (ibz-zero-p (aref a 3 1)) (ibz-zero-p (aref a 3 2))))

(defun qf-eval (qf coord)
  (let* ((sum (m4-eval qf coord))
         (acc (ibz-mul (svref sum 0) (svref coord 0))))
    (loop for i from 1 below 4 do (setf acc (ibz-add acc (ibz-mul (svref sum i) (svref coord i)))))
    acc))

;;; --- algebra elements, lattices, ideals --------------------------------------------------

(defstruct (qelem (:constructor make-qelem (denom coord)) (:copier nil))
  "(c0 + c1 i + c2 j + c3 ij) / denom, not necessarily normalised."
  denom coord)

(defun qelem-copy (e) (make-qelem (qelem-denom e) (copy-seq (qelem-coord e))))
(defun qelem-zero () (make-qelem (zset 1 2) (v4-zero)))
(defun qelem-set (denom c0 c1 c2 c3) (make-qelem (zset denom) (v4-set c0 c1 c2 c3)))
(defun qelem-scalar (num den) (let ((e (qelem-zero))) (setf (qelem-denom e) den (svref (qelem-coord e) 0) num) e))

(defstruct (qlat (:constructor make-qlat (denom basis)) (:copier nil))
  "The columns of BASIS (a 4x4 array) divided by DENOM."
  denom basis)

(defun qlat-copy (l) (make-qlat (qlat-denom l) (m-copy (qlat-basis l))))
(defun qlat-init () (make-qlat (zset 1 2) (m4-zero)))
(defun qlat-o0 ()
  (let* ((o (qlat-init)) (b (qlat-basis o)))
    (setf (qlat-denom o) (zset 2 3)
          (aref b 0 0) (zset 2 3) (aref b 1 1) (zset 2 3) (aref b 2 2) (zset 1 2)
          (aref b 1 2) (zset 1 2) (aref b 3 3) (zset 1 2) (aref b 0 3) (zset 1 2))
    o))

(defstruct (qideal (:constructor make-qideal (x y norm)) (:copier nil))
  "A left O0-ideal in inert Hermite normal form."
  x y norm)

(defun qideal-copy (i) (make-qideal (qideal-x i) (qideal-y i) (qideal-norm i)))

;;; --- the parameter set (mod.rs LllConfig / QuatAlg, params.rs) --------------------------------

(defclass lll-config ()
  ((lambda :initarg :lambda :reader lll-lambda)
   (prime-bits :initarg :prime-bits :reader lll-prime-bits)
   (sqrt-p-bits :initarg :sqrt-p-bits :reader lll-sqrt-p-bits)
   (norm :initarg :norm :reader lll-norm)
   (gap-pub :initarg :gap-pub :reader lll-gap-pub)
   (u-bits :initarg :u-bits :reader lll-u-bits)
   (p-bits :initarg :p-bits :reader lll-p-bits)
   (head :initarg :head :reader lll-head)
   (l-bits :initarg :l-bits :reader lll-l-bits)
   (d-shift :initarg :d-shift :reader lll-d-shift)
   (e-bits :initarg :e-bits :reader lll-e-bits)
   (block-u-bits :initarg :block-u-bits :reader lll-block-u-bits)
   (lg-outer-its :initarg :lg-outer-its :reader lll-lg-outer-its)
   (gram-tot-bits :initarg :gram-tot-bits :reader lll-gram-tot-bits)
   (gram-work-bits :initarg :gram-work-bits :reader lll-gram-work-bits)
   (nr-rounds :initarg :nr-rounds :reader lll-nr-rounds)
   (tours :initarg :tours :reader lll-tours)
   (hnf-bits :initarg :hnf-bits :reader lll-hnf-bits)
   (ainv-bits :initarg :ainv-bits :reader lll-ainv-bits)
   (basis-bits :initarg :basis-bits :reader lll-basis-bits)
   (gram-bits :initarg :gram-bits :reader lll-gram-bits)
   (gram-shift :initarg :gram-shift :reader lll-gram-shift)
   (gram-out-bits :initarg :gram-out-bits :reader lll-gram-out-bits))
  (:documentation "lll_config.h: the per-level bounds of the lattice reduction."))

(defun %limb-align (bits) (* 64 (ceiling bits 64)))

(defun lll-config-derive (lam prime-bits sqrt-p-bits ibz-max-bits)
  (let* ((norm (+ prime-bits lam))
         (gap-pub (- (* 2 norm) prime-bits))
         (u-bits (%limb-align (+ (truncate gap-pub 4) (truncate lam 2))))
         (p-bits (%limb-align (+ (* 2 u-bits) lam)))
         (head u-bits)
         (l-bits (%limb-align (+ p-bits head)))
         (d-shift (- prime-bits lam (truncate lam 2)))
         (e-bits (- (%limb-align (* 2 norm)) d-shift))
         (block-u-bits (%limb-align (+ (truncate gap-pub 4) (truncate lam 2))))
         (lg-outer-its (truncate block-u-bits 8))
         (gram-tot-bits (%limb-align (max (+ gap-pub lam) 0)))
         (gram-work-bits (+ gram-tot-bits 32))
         (nr-rounds 5)
         (tours (+ (1- (integer-length gap-pub)) 4))
         (hnf-bits (+ norm 2))
         (ainv-bits (+ u-bits 32))
         (basis-bits (%limb-align (+ hnf-bits ainv-bits 2)))
         (gram-bits (+ e-bits 40))
         (gram-shift d-shift)
         (gram-out-bits (+ gram-bits gram-shift)))
    (assert (>= (+ (ash (- 61 2) nr-rounds) 2) (+ p-bits 4)))
    (assert (<= gram-work-bits ibz-max-bits))
    (assert (and (> gap-pub 0) (>= l-bits (+ p-bits head)) (>= (+ e-bits d-shift) (* 2 norm))
                 (>= gram-tot-bits (+ gap-pub lam)) (> block-u-bits (1+ (truncate gap-pub 4)))
                 (>= ibz-max-bits (+ e-bits block-u-bits)) (>= ibz-max-bits (+ l-bits block-u-bits))
                 (>= ibz-max-bits (+ hnf-bits ainv-bits)) (>= ibz-max-bits basis-bits)
                 (>= ibz-max-bits gram-bits) (>= ibz-max-bits gram-out-bits)))
    (make-instance 'lll-config
                   :lambda lam :prime-bits prime-bits :sqrt-p-bits sqrt-p-bits :norm norm :gap-pub gap-pub
                   :u-bits u-bits :p-bits p-bits :head head :l-bits l-bits :d-shift d-shift :e-bits e-bits
                   :block-u-bits block-u-bits :lg-outer-its lg-outer-its :gram-tot-bits gram-tot-bits
                   :gram-work-bits gram-work-bits :nr-rounds nr-rounds :tours tours :hnf-bits hnf-bits
                   :ainv-bits ainv-bits :basis-bits basis-bits :gram-bits gram-bits :gram-shift gram-shift
                   :gram-out-bits gram-out-bits)))

(defun lll-lg-outer-its-for-round (cfg round)
  (let* ((shift (truncate (if (> round 1) (- round 1) 0) 3))
         (its (ash (lll-lg-outer-its cfg) (- (if (> shift 24) 24 shift)))))
    (if (> its 4) its 4)))

(defclass quat-alg ()
  ((p :initarg :p :reader quat-alg-p)
   (sqrt-p :initarg :sqrt-p :reader quat-alg-sqrt-p)
   (p-bits :initarg :p-bits :reader quat-alg-p-bits)
   (sqrt-p-bits :initarg :sqrt-p-bits :reader quat-alg-sqrt-p-bits)
   (lambda :initarg :lambda :reader quat-alg-lambda)
   (primality-num-iter :initarg :primality-num-iter :reader quat-alg-primality-num-iter)
   (equiv-bound-coeff :initarg :equiv-bound-coeff :reader quat-alg-equiv-bound-coeff)
   (qlapoty-used-power-of-two :initarg :qlapoty-used-power-of-two :reader quat-alg-qlapoty-used-power-of-two)
   (prime-cofactor :initarg :prime-cofactor :reader quat-alg-prime-cofactor)
   (o0 :initarg :o0 :reader quat-alg-o0)
   (lll :initarg :lll :reader quat-alg-lll))
  (:documentation "The algebra (-1, -p) with the per-level constants (quat/mod.rs QuatAlg)."))

(defun %ibz-tight (bytes)
  (let ((x (ibz-from-le-bytes bytes))) (ibz-with-bound x (1+ (ibz-bitsize x)))))

(defun make-quat-alg (p-le sqrt-p-le cofactor-le lam primality-num-iter equiv-bound-coeff qlapoty-power)
  (let* ((p (%ibz-tight p-le)) (sqrt-p (%ibz-tight sqrt-p-le)) (cof (%ibz-tight cofactor-le))
         (p-bits (ibz-bitsize p)) (sqrt-p-bits (ibz-bitsize sqrt-p)))
    (make-instance 'quat-alg :p p :sqrt-p sqrt-p :p-bits p-bits :sqrt-p-bits sqrt-p-bits :lambda lam
                             :primality-num-iter primality-num-iter :equiv-bound-coeff equiv-bound-coeff
                             :qlapoty-used-power-of-two qlapoty-power :prime-cofactor cof :o0 (qlat-o0)
                             :lll (lll-config-derive lam p-bits sqrt-p-bits (ibz-max-bits)))))

;; precomp/p324_3.rs SQRT_P_LE, QLAPOTY_USED_POWER_OF_TWO; params/sqisign_v3.rs p324_3
(defparameter +sqrt-p-le+ (integer->le-bytes (isqrt +p+) 41) "isqrt(p), 41 bytes LE (SQRT_P_LE).")
(defconstant +qlapoty-used-power-of-two+ 322)
(defconstant +primality-num-iter+ 64)
(defconstant +equiv-bound-coeff+ 15)
(defconstant +degree-norm-bits+ 582)
(defparameter +ri-cofactor-le+ (integer->le-bytes (+ #x55 (ash 4 (* 8 18))) 19) "RI_COFACTOR_LE.")
(defparameter +deg-mix-le+
  (integer->le-bytes (+ #x9b (ash (1- (ash 1 320)) 256) (ash #x2f (* 8 72))) 73)
  "D_mix = next_prime(p 2^256), 73 bytes LE (DEG_MIX_LE).")

(defun make-quat-alg-level1 ()
  (make-quat-alg (integer->le-bytes +p+ +fp-bytes+) +sqrt-p-le+ +ri-cofactor-le+ 128
                 +primality-num-iter+ +equiv-bound-coeff+ +qlapoty-used-power-of-two+))

(defvar *quat-alg* nil "The level I parameter set, built on first use.")
(defun %alg () (or *quat-alg* (setf *quat-alg* (make-quat-alg-level1))))

(defun %sec-degree ()
  "SEC_DEGREE = COM_DEGREE = D_mix, with the reference's bound DEGREE_NORM_BITS + 1."
  (ibz-with-bound (ibz-from-le-bytes +deg-mix-le+) (1+ +degree-norm-bits+)))

;;; --- algebra.rs -----------------------------------------------------------------------------

(defun coord-mul (a b alg)
  (let ((p (quat-alg-p alg)) (s0 (ibz-zero)) (s1 (ibz-zero)) (s2 (ibz-zero)) (s3 (ibz-zero)))
    (macrolet ((a (i) `(svref a ,i)) (b (i) `(svref b ,i)))
      (setf s0 (ibz-sub s0 (ibz-mul (a 2) (b 2))))
      (setf s0 (ibz-sub s0 (ibz-mul (a 3) (b 3))))
      (setf s0 (ibz-mul s0 p))
      (setf s0 (ibz-add s0 (ibz-mul (a 0) (b 0))))
      (setf s0 (ibz-sub s0 (ibz-mul (a 1) (b 1))))
      (setf s1 (ibz-add s1 (ibz-mul (a 2) (b 3))))
      (setf s1 (ibz-sub s1 (ibz-mul (a 3) (b 2))))
      (setf s1 (ibz-mul s1 p))
      (setf s1 (ibz-add s1 (ibz-mul (a 0) (b 1))))
      (setf s1 (ibz-add s1 (ibz-mul (a 1) (b 0))))
      (setf s2 (ibz-add s2 (ibz-mul (a 0) (b 2))))
      (setf s2 (ibz-add s2 (ibz-mul (a 2) (b 0))))
      (setf s2 (ibz-sub s2 (ibz-mul (a 1) (b 3))))
      (setf s2 (ibz-add s2 (ibz-mul (a 3) (b 1))))
      (setf s3 (ibz-add s3 (ibz-mul (a 0) (b 3))))
      (setf s3 (ibz-add s3 (ibz-mul (a 3) (b 0))))
      (setf s3 (ibz-sub s3 (ibz-mul (a 2) (b 1))))
      (setf s3 (ibz-add s3 (ibz-mul (a 1) (b 2)))))
    (v4 s0 s1 s2 s3)))

(defun qelem-equal-denom (a b)
  (let* ((g (ibz-gcd (qelem-denom a) (qelem-denom b)))
         (da (ibz-div (qelem-denom a) g))
         (db (ibz-div (qelem-denom b) g))
         (ra (qelem-copy a)) (rb (qelem-copy b)))
    (dotimes (i 4)
      (setf (svref (qelem-coord ra) i) (ibz-mul (svref (qelem-coord a) i) db)
            (svref (qelem-coord rb) i) (ibz-mul (svref (qelem-coord b) i) da)))
    (let ((d (ibz-mul (ibz-mul da db) g)))
      (setf (qelem-denom ra) d (qelem-denom rb) d)
      (values ra rb))))

(defun qelem-add (a b)
  (multiple-value-bind (ra rb) (qelem-equal-denom a b)
    (make-qelem (qelem-denom ra) (v4-add (qelem-coord ra) (qelem-coord rb)))))
(defun qelem-sub (a b)
  (multiple-value-bind (ra rb) (qelem-equal-denom a b)
    (make-qelem (qelem-denom ra) (v4-sub (qelem-coord ra) (qelem-coord rb)))))
(defun qelem-mul (a b alg)
  (make-qelem (ibz-mul (qelem-denom a) (qelem-denom b)) (coord-mul (qelem-coord a) (qelem-coord b) alg)))

(defun qelem-norm (e alg)
  "(values numerator denominator), both positive, in lowest terms."
  (let* ((c (qelem-coord e))
         (norm (ibz-add (ibz-mul (svref c 3) (svref c 3)) (ibz-mul (svref c 2) (svref c 2)))))
    (setf norm (ibz-mul norm (quat-alg-p alg)))
    (setf norm (ibz-add norm (ibz-mul (svref c 0) (svref c 0))))
    (setf norm (ibz-add norm (ibz-mul (svref c 1) (svref c 1))))
    (let* ((nd (ibz-mul (qelem-denom e) (qelem-denom e)))
           (g (ibz-gcd norm nd)))
      (values (ibz-abs (ibz-div norm g)) (ibz-abs (ibz-div nd g))))))

(defun qelem-conj (e)
  (let ((c (qelem-coord e)))
    (make-qelem (qelem-denom e) (v4 (svref c 0) (ibz-neg (svref c 1)) (ibz-neg (svref c 2)) (ibz-neg (svref c 3))))))

(defun qelem-scalar-mul (e s) (make-qelem (qelem-denom e) (v4-scalar-mul (qelem-coord e) s)))

(defun qelem-normalize (e)
  "Divide out the content and make the denominator positive; returns a fresh element."
  (let* ((e (qelem-copy e))
         (g (ibz-gcd (v4-content (qelem-coord e)) (qelem-denom e))))
    (setf (qelem-denom e) (ibz-div (qelem-denom e) g))
    (setf (qelem-coord e) (v4-scalar-div (qelem-coord e) g))
    (let ((sign (zset (if (ibz> (ibz-zero) (qelem-denom e)) -1 1) 2)))
      (setf (qelem-coord e) (v4-scalar-mul (qelem-coord e) sign))
      (setf (qelem-denom e) (ibz-mul (qelem-denom e) sign)))
    e))

(defun qelem-zero-p (e) (v4-zero-p (qelem-coord e)))
(defun qelem-equals (a b) (qelem-zero-p (qelem-sub a b)))

(defun qelem-make-primitive (e order)
  "(values primitive-coords content)."
  (multiple-value-bind (ok prim) (qlat-contains order e)
    (declare (ignore ok))
    (let ((content (v4-content prim)))
      (unless (ibz-zero-p content)
        (dotimes (i 4) (setf (svref prim i) (ibz-div (svref prim i) content))))
      (values prim content))))

;;; --- lattice.rs (sample_from_ball is in quat-ideal.lisp) ----------------------------------------

(defun qlat-reduce-denom (l)
  (let* ((g (ibz-gcd (m4-gcd (qlat-basis l)) (qlat-denom l))))
    (make-qlat (ibz-abs (ibz-div (qlat-denom l) g)) (m4-scalar-div (qlat-basis l) g))))

(defun qlat-contains (l e)
  "(values in-lattice-p coordinates) for a triangular full-rank basis."
  (let* ((res t)
         (elem-vec (v4-scalar-mul (qelem-coord e) (qlat-denom l)))
         (prod (m4-scalar-mul (qlat-basis l) (qelem-denom e)))
         (coords (v4-zero)))
    (loop for i from 3 downto 0
          do (multiple-value-bind (q r) (ibz-div (svref elem-vec i) (aref prod i i))
               (setf (svref coords i) q res (and res (ibz-zero-p r)))
               (let ((col (v4 (aref prod 0 i) (aref prod 1 i) (aref prod 2 i) (aref prod 3 i))))
                 (setf elem-vec (v4-sub elem-vec (v4-scalar-mul col (svref coords i)))))))
    (values res coords)))

(defun qlat-gram (l alg)
  (let ((g (m4-zero)) (b (qlat-basis l)))
    (dotimes (i 4)
      (loop for j from 0 to i
            do (let ((acc (ibz-zero)))
                 (dotimes (k 4)
                   (let ((tmp (ibz-mul (aref b k i) (aref b k j))))
                     (when (>= k 2) (setf tmp (ibz-mul tmp (quat-alg-p alg))))
                     (setf acc (ibz-add acc tmp))))
                 (setf (aref g i j) (ibz-mul acc (ibz-two))))))
    (dotimes (i 4 g)
      (loop for j from (1+ i) below 4 do (setf (aref g i j) (aref g j i))))))

;;; --- stdorder.rs ----------------------------------------------------------------------------

(defun qelem-to-o0-basis (e)
  (let ((c (qelem-coord e)) (v (v4-zero)))
    (setf (svref v 2) (ibz-mul-2exp (svref c 2) 1)
          (svref v 3) (ibz-mul-2exp (svref c 3) 1)
          (svref v 0) (ibz-sub (svref c 0) (svref c 3))
          (svref v 1) (ibz-sub (svref c 1) (svref c 2)))
    (dotimes (i 4 v) (setf (svref v i) (ibz-div (svref v i) (qelem-denom e))))))

(defun qelem-mod-o0 (e m alg)
  (let ((coords (qelem-to-o0-basis e)))
    (dotimes (i 4) (setf (svref coords i) (ibz-modulo (svref coords i) m)))
    (let* ((o0 (quat-alg-o0 alg))
           (red (make-qelem (qlat-denom o0) (m4-eval (qlat-basis o0) coords)))
           (len-n (ibz-get-bound m)))
      (dotimes (i 4 red) (sb! (svref (qelem-coord red) i) (+ len-n 2))))))

;;; --- integers.rs ----------------------------------------------------------------------------

(defun cornacchia-prime (p)
  "(values x y) with x^2 + y^2 = p and 0 <= x <= y, or NIL."
  (cond ((ibz= p (ibz-two)) (values (zset 1 2) (zset 1 2)))
        ((ibz= p (ibz-one)) (values (ibz-zero) (zset 1 2)))
        ((/= (logand (ibz-get p) 3) 1) nil)
        (t (let ((root (ibz-sqrt-m1-mod-verified p)))
             (when root
               (multiple-value-bind (x y) (dim2-sumofsquares p root)
                 (let ((sum (ibz-add (ibz-mul x x) (ibz-mul y y))))
                   (when (ibz> x y) (rotatef x y))
                   (when (ibz= sum p) (values x y)))))))))
