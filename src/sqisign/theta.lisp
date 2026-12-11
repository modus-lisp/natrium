;;;; SQIsign: (2,2)-isogeny chains between elliptic products in the theta
;;;; model. Transcribed from sqisign-verify 0.6.1 src/theta/ (mod, structure,
;;;; isogeny, gluing, splitting, chain), restricted to what round 3 calls:
;;;; theta_chain_compute_and_eval (no snapshots, dual caches or general points).

(in-package #:natrium.sqisign)

(export '(make-theta-point theta-point-x theta-point-y theta-point-z theta-point-tt
          make-couple-point couple-point-p1 couple-point-p2
          make-couple-curve couple-curve-e1 couple-curve-e2
          make-theta-kernel theta-kernel-t1 theta-kernel-t2 theta-kernel-from-bases
          couple-point-double couple-point-double-iter
          theta-chain-compute-and-eval))

(defstruct (theta-point (:constructor make-theta-point (x y z tt))) x y z tt)
(defstruct (couple-point (:constructor make-couple-point (p1 p2))) p1 p2)
(defstruct (couple-curve (:constructor make-couple-curve (e1 e2))) e1 e2)
(defstruct (theta-kernel (:constructor make-theta-kernel (t1 t2))) t1 t2)
(defstruct (theta-structure (:conc-name ts-))
  inv-dual-null-point dbl-data inv-sqr-null-point precomputation)

(defun theta-point-zero () (make-theta-point (fp2-zero) (fp2-zero) (fp2-zero) (fp2-zero)))

(defun couple-point-double (p e12)
  (make-couple-point (ec-dbl (couple-point-p1 p) (couple-curve-e1 e12))
                     (ec-dbl (couple-point-p2 p) (couple-curve-e2 e12))))

(defun couple-point-double-iter (p n e12)
  (dotimes (i n p) (setf p (couple-point-double p e12))))

(defun theta-kernel-from-bases (b1 b2)
  (make-theta-kernel (make-couple-point (ec-basis-p b1) (ec-basis-p b2))
                     (make-couple-point (ec-basis-q b1) (ec-basis-q b2))))

;;; structure.rs

(defun theta-hadamard (p)
  (let ((t1 (fp2-add (theta-point-x p) (theta-point-y p)))
        (t2 (fp2-sub (theta-point-x p) (theta-point-y p)))
        (t3 (fp2-add (theta-point-z p) (theta-point-tt p)))
        (t4 (fp2-sub (theta-point-z p) (theta-point-tt p))))
    (make-theta-point (fp2-add t1 t3) (fp2-add t2 t4) (fp2-sub t1 t3) (fp2-sub t2 t4))))

(defun theta-invert-point (p)
  (let ((a (fp2-mul (theta-point-x p) (theta-point-y p)))
        (d (fp2-mul (theta-point-z p) (theta-point-tt p))))
    (make-theta-point (fp2-mul (theta-point-y p) d) (fp2-mul (theta-point-x p) d)
                      (fp2-mul (theta-point-tt p) a) (fp2-mul (theta-point-z p) a))))

(defun theta-pointwise-square (p)
  (make-theta-point (fp2-sqr (theta-point-x p)) (fp2-sqr (theta-point-y p))
                    (fp2-sqr (theta-point-z p)) (fp2-sqr (theta-point-tt p))))

(defun theta-pointwise-product (p q)
  (make-theta-point (fp2-mul (theta-point-x p) (theta-point-x q)) (fp2-mul (theta-point-y p) (theta-point-y q))
                    (fp2-mul (theta-point-z p) (theta-point-z q)) (fp2-mul (theta-point-tt p) (theta-point-tt q))))

(defun theta-to-squared (p) (theta-hadamard (theta-pointwise-square p)))

(defun theta-product-point-p (p)
  (fp2= (fp2-mul (theta-point-x p) (theta-point-tt p)) (fp2-mul (theta-point-y p) (theta-point-z p))))

(defun theta-has-zero-p (p)
  (or (fp2-zero-p (theta-point-x p)) (fp2-zero-p (theta-point-y p))
      (fp2-zero-p (theta-point-z p)) (fp2-zero-p (theta-point-tt p))))

(defun ts-dual-null-point (s)
  (let* ((d (ts-dbl-data s))
         (tmp (fp2-mul (theta-point-x d) (theta-point-tt d))))
    (make-theta-point (fp2-mul tmp (theta-point-y d)) (fp2-mul tmp (theta-point-z d))
                      (theta-point-tt (ts-inv-dual-null-point s)) (theta-point-z (ts-inv-dual-null-point s)))))

(defun ts-precompute (s)
  (unless (ts-precomputation s)
    (setf (ts-inv-sqr-null-point s) (theta-invert-point (theta-to-squared (ts-dual-null-point s)))
          (ts-precomputation s) t)))

(defun ts-double (s p)
  (ts-precompute s)
  (theta-pointwise-product
   (theta-hadamard (theta-pointwise-product (theta-pointwise-square (theta-to-squared p))
                                            (ts-inv-sqr-null-point s)))
   (ts-inv-dual-null-point s)))

(defun ts-double-iter (s p n)
  (dotimes (i n p) (setf p (ts-double s p))))

;;; isogeny.rs

(defun theta-isogeny-compute (t1-8 t2-8 dual-domain verify)
  "The codomain theta-structure of the isogeny with kernel <T1-8, T2-8>, or NIL."
  (let ((tt1 (theta-to-squared (if dual-domain (theta-hadamard t1-8) t1-8)))
        (tt2 (theta-to-squared (if dual-domain (theta-hadamard t2-8) t2-8))))
    (unless (and verify
                 (or (fp2-zero-p (theta-point-x tt2)) (fp2-zero-p (theta-point-y tt2))
                     (fp2-zero-p (theta-point-z tt2)) (fp2-zero-p (theta-point-tt tt2))
                     (fp2-zero-p (theta-point-x tt1)) (fp2-zero-p (theta-point-y tt1))))
      (let* ((t1 (fp2-mul (theta-point-y tt1) (theta-point-tt tt2)))
             (t2 (fp2-mul (theta-point-x tt1) (theta-point-z tt2)))
             (inv (make-theta-point (fp2-mul t1 (theta-point-z tt2)) (fp2-mul t2 (theta-point-tt tt2))
                                    (fp2-mul t1 (theta-point-x tt2)) (fp2-mul t2 (theta-point-y tt2))))
             (dbl (make-theta-point (theta-point-x tt2) (theta-point-x tt1)
                                    (theta-point-y tt1) (theta-point-y tt2))))
        (unless (and verify
                     (not (fp2= (fp2-mul (theta-point-z tt1) (theta-point-z inv))
                                (fp2-mul (theta-point-tt tt1) (theta-point-tt inv)))))
          (make-theta-structure :inv-dual-null-point inv :dbl-data dbl
                                :inv-sqr-null-point (theta-point-zero) :precomputation nil))))))

(defun theta-isogeny-eval (codomain p dual-domain)
  (theta-pointwise-product (theta-to-squared (if dual-domain (theta-hadamard p) p))
                           (ts-inv-dual-null-point codomain)))

;;; gluing.rs

(defun %verify-two-torsion (k1-2 k2-2 e12)
  (let ((e1 (couple-curve-e1 e12)) (e2 (couple-curve-e2 e12)))
    (and (ec-point-two-torsion-p (couple-point-p1 k1-2) e1)
         (ec-point-two-torsion-p (couple-point-p2 k1-2) e2)
         (ec-point-two-torsion-p (couple-point-p1 k2-2) e1)
         (ec-point-two-torsion-p (couple-point-p2 k2-2) e2)
         (not (ec-point= (couple-point-p1 k1-2) (couple-point-p1 k2-2)))
         (not (ec-point= (couple-point-p2 k1-2) (couple-point-p2 k2-2))))))

(defun %gluing-ladder (p r diff-x pow2 curve)
  (let ((r1 p) (r0 r) (pq (make-ec-point diff-x (fp2-one))))
    (dotimes (i pow2) (multiple-value-setq (r1 r0) (xdbladd r1 r0 pq (ec-curve-a24 curve) t)))
    (cons r1 r0)))

(defun %matrix-apply (m p t-not-zero)
  "M is a 4x4 array of Fp2."
  (flet ((row (r)
           (let ((acc (fp2-add (fp2-add (fp2-mul (theta-point-x p) (aref m r 0))
                                        (fp2-mul (theta-point-y p) (aref m r 1)))
                               (fp2-mul (theta-point-z p) (aref m r 2)))))
             (if t-not-zero (fp2-add acc (fp2-mul (theta-point-tt p) (aref m r 3))) acc))))
    (make-theta-point (row 0) (row 1) (row 2) (row 3))))

(defun %couple-point-to-theta (m cp)
  (let ((p1 (couple-point-p1 cp)) (p2 (couple-point-p2 cp)))
    (%matrix-apply m (make-theta-point (fp2-mul (ec-point-x p1) (ec-point-x p2))
                                       (fp2-mul (ec-point-x p1) (ec-point-z p2))
                                       (fp2-mul (ec-point-x p2) (ec-point-z p1))
                                       (fp2-mul (ec-point-z p1) (ec-point-z p2)))
                   t)))

(defun %compute-symmetric-element (t1-4 t2-4)
  "(values delta g1 g2 g3), each g a list (s00 s01 s10)."
  (let ((pos 255)
        (r1 (fp2-add (ec-point-x t1-4) (ec-point-z t1-4)))
        (s1 (fp2-sub (ec-point-x t1-4) (ec-point-z t1-4)))
        (r2 (fp2-add (ec-point-x t2-4) (ec-point-z t2-4)))
        (s2 (fp2-sub (ec-point-x t2-4) (ec-point-z t2-4))))
    (when (fp2-zero-p s1) (setf pos 0))
    (when (fp2-zero-p r1) (setf pos 1))
    (when (fp2-zero-p s2) (setf pos 2))
    (when (fp2-zero-p r2) (setf pos 3))
    (let* ((s2 (fp2-mul r1 s2))
           (r1 (fp2-mul-by-i s2 t))
           (r2 (fp2-mul r2 s1))
           (s1 (fp2-add r1 r2))
           (s2 (fp2-sub r1 r2)))
      (when (fp2-zero-p s1) (setf pos 4))
      (when (fp2-zero-p s2) (setf pos 5))
      (let* ((pos01 (zerop (ash pos -1)))
             (tmp1 (if pos01 (ec-point-x t2-4) (ec-point-x t1-4)))
             (tmp2 (if pos01 (ec-point-z t2-4) (ec-point-z t1-4)))
             (s1 (fp2-sqr tmp1))
             (s2 (fp2-sqr tmp2))
             (delta (fp2-sub s1 s2))
             (r1 (fp2-add s1 s2))
             (r2 (fp2-mul tmp1 tmp2))
             (r2 (fp2-add r2 r2))
             (g1 (list (fp2-neg r1) r2 (fp2-neg r2)))
             (d-signed (if (logbitp 0 pos) delta (fp2-neg delta)))
             (g2 (list (fp2-zero) d-signed d-signed)))
        (when pos01 (rotatef g1 g2))
        (let* ((flg1 (member pos '(0 3 4)))
               (flg2 (member pos '(1 2 5)))
               (g3 (list (fp2-mul-by-i r2 flg1) (fp2-mul-by-i r1 flg2) (fp2-mul-by-i r1 flg1))))
          (when (= (ash pos -1) 2) (rotatef g2 g3))
          (values delta g1 g2 g3))))))

(defun %basis-compute (k1-4 k2-4)
  (multiple-value-bind (d1 a1 a2 a3) (%compute-symmetric-element (couple-point-p1 k1-4) (couple-point-p1 k2-4))
    (multiple-value-bind (d2 b1 b2 b3) (%compute-symmetric-element (couple-point-p2 k1-4) (couple-point-p2 k2-4))
      (let ((delta12 (fp2-mul d1 d2))
            (m (make-array '(4 4))))
        (macrolet ((s00 (g) `(first ,g)) (s01 (g) `(second ,g)) (s10 (g) `(third ,g)))
          (flet ((m* (a b) (fp2-mul a b)) (m+ (a b) (fp2-add a b)) (m- (a b) (fp2-sub a b)))
            (setf (aref m 0 0) (m- (m+ (m+ delta12 (m* (s00 a1) (s00 b1))) (m* (s00 a2) (s00 b2))) (m* (s00 a3) (s00 b3)))
                  (aref m 0 1) (m- (m+ (m* (s00 a1) (s01 b1)) (m* (s00 a2) (s01 b2))) (m* (s00 a3) (s01 b3)))
                  (aref m 0 2) (m- (m+ (m* (s01 a1) (s00 b1)) (m* (s01 a2) (s00 b2))) (m* (s01 a3) (s00 b3)))
                  (aref m 0 3) (m- (m+ (m* (s01 a1) (s01 b1)) (m* (s01 a2) (s01 b2))) (m* (s01 a3) (s01 b3))))
            (setf (aref m 1 0) (m+ (m* (s00 b2) (aref m 0 0)) (m* (s10 b2) (aref m 0 1)))
                  (aref m 1 1) (m- (m* (s01 b2) (aref m 0 0)) (m* (s00 b2) (aref m 0 1)))
                  (aref m 1 2) (m+ (m* (s00 b2) (aref m 0 2)) (m* (s10 b2) (aref m 0 3)))
                  (aref m 1 3) (m- (m* (s01 b2) (aref m 0 2)) (m* (s00 b2) (aref m 0 3))))
            (setf (aref m 2 0) (m+ (m* (s00 a1) (aref m 0 0)) (m* (s10 a1) (aref m 0 2)))
                  (aref m 2 1) (m+ (m* (s00 a1) (aref m 0 1)) (m* (s10 a1) (aref m 0 3)))
                  (aref m 2 2) (m- (m* (s01 a1) (aref m 0 0)) (m* (s00 a1) (aref m 0 2)))
                  (aref m 2 3) (m- (m* (s01 a1) (aref m 0 1)) (m* (s00 a1) (aref m 0 3))))
            (setf (aref m 3 0) (m+ (m* (s00 a1) (aref m 1 0)) (m* (s10 a1) (aref m 1 2)))
                  (aref m 3 1) (m+ (m* (s00 a1) (aref m 1 1)) (m* (s10 a1) (aref m 1 3)))
                  (aref m 3 2) (m- (m* (s01 a1) (aref m 1 0)) (m* (s00 a1) (aref m 1 2)))
                  (aref m 3 3) (m- (m* (s01 a1) (aref m 1 1)) (m* (s00 a1) (aref m 1 3))))
            (dotimes (j 4)
              (setf (aref m 0 j) (m* (aref m 0 j) delta12)
                    (aref m 1 j) (m* (aref m 1 j) d1)
                    (aref m 2 j) (m* (aref m 2 j) d2)))))
        m))))

(defstruct (%gluing (:conc-name %gl-)) inv-image-k1-8 inv-image-k2-8 matrix inv-dual-theta-null codomain)

(defun %gluing-compute (e12 k1-8 k2-8 dual-codomain verify)
  (let* ((k1-4 (couple-point-double k1-8 e12))
         (k2-4 (couple-point-double k2-8 e12))
         (k1-2 (couple-point-double k1-4 e12))
         (k2-2 (couple-point-double k2-4 e12)))
    (when (and verify (not (%verify-two-torsion k1-2 k2-2 e12)))
      (return-from %gluing-compute nil))
    (let* ((m (%basis-compute k1-4 k2-4))
           (tt1 (theta-to-squared (%couple-point-to-theta m k1-8)))
           (tt2 (theta-to-squared (%couple-point-to-theta m k2-8))))
      (unless (and (fp2-zero-p (theta-point-tt tt1)) (fp2-zero-p (theta-point-tt tt2)))
        (return-from %gluing-compute nil))
      (when (or (fp2-zero-p (theta-point-x tt1)) (fp2-zero-p (theta-point-x tt2))
                (fp2-zero-p (theta-point-y tt1)) (fp2-zero-p (theta-point-z tt2))
                (fp2-zero-p (theta-point-z tt1)))
        (return-from %gluing-compute nil))
      (let* ((codomain (make-theta-point (fp2-mul (theta-point-x tt1) (theta-point-x tt2))
                                         (fp2-mul (theta-point-y tt1) (theta-point-x tt2))
                                         (fp2-mul (theta-point-x tt1) (theta-point-z tt2))
                                         (fp2-zero)))
             (idtn (make-theta-point (fp2-mul (theta-point-y tt1) (theta-point-z tt2))
                                     (theta-point-z codomain) (theta-point-y codomain) (fp2-zero)))
             (ik1x (fp2-mul (theta-point-z tt1) (theta-point-z idtn)))
             (ik1z (fp2-mul (theta-point-x tt1) (theta-point-x idtn)))
             (ik2x (fp2-mul (theta-point-y tt2) (theta-point-y idtn)))
             (ik2y (fp2-mul (theta-point-x tt2) (theta-point-x idtn))))
        (make-%gluing :inv-image-k1-8 (make-theta-point ik1x ik1x ik1z ik1z)
                      :inv-image-k2-8 (make-theta-point ik2x ik2y ik2x ik2y)
                      :matrix m :inv-dual-theta-null idtn
                      :codomain (if dual-codomain codomain (theta-hadamard codomain)))))))

(defun %gluing-eval-point-bary (g c1 c2 aux-inv dual-codomain)
  "C1, C2 are barycentric coordinates (u v w)."
  (destructuring-bind (u1 v1 w1) c1
    (destructuring-bind (u2 v2 w2) c2
      (let* ((t1x (fp2-add (fp2-mul u1 u2) (fp2-mul v1 v2)))
             (t1 (make-theta-point t1x (fp2-mul u1 w2) (fp2-mul w1 u2) (fp2-mul w1 w2)))
             (t2 (make-theta-point (fp2-sub (fp2-mul (fp2-add u1 v1) (fp2-add u2 v2)) t1x)
                                   (fp2-mul v1 w2) (fp2-mul w1 v2) (fp2-zero)))
             (t1 (theta-pointwise-square (%matrix-apply (%gl-matrix g) t1 t)))
             (t2 (theta-pointwise-square (%matrix-apply (%gl-matrix g) t2 nil)))
             (diff (make-theta-point (fp2-sub (theta-point-x t1) (theta-point-x t2))
                                     (fp2-sub (theta-point-y t1) (theta-point-y t2))
                                     (fp2-sub (theta-point-z t1) (theta-point-z t2))
                                     (fp2-sub (theta-point-tt t1) (theta-point-tt t2))))
             (image (theta-pointwise-product (theta-hadamard diff) aux-inv)))
        (if dual-codomain image (theta-hadamard image))))))

(defun %gluing-eval-point-special-case (g p dual-codomain)
  (let ((tt (theta-to-squared (%couple-point-to-theta (%gl-matrix g) p))))
    (when (fp2-zero-p (theta-point-tt tt))
      (let* ((n (%gl-inv-dual-theta-null g))
             (image (make-theta-point (fp2-mul (theta-point-x tt) (theta-point-x n))
                                      (fp2-mul (theta-point-y tt) (theta-point-y n))
                                      (fp2-mul (theta-point-z tt) (theta-point-z n))
                                      (fp2-zero))))
        (if dual-codomain image (theta-hadamard image))))))

(defconstant +theta-stack+ 16)
(defconstant +theta-max-points+ 8)

(defun %bary (p q pmq) (multiple-value-list (ec-points-to-bary-coordinates p q pmq)))

(defun %start-chain (todo e12 ker points verify)
  "(values first-step theta-q1 theta-q2 current images) or NIL; mutates TODO."
  (let* ((kp (list (couple-point-p1 (theta-kernel-t1 ker)) (couple-point-p2 (theta-kernel-t1 ker))
                   (couple-point-p1 (theta-kernel-t2 ker)) (couple-point-p2 (theta-kernel-t2 ker))))
         (kp (mapcar (lambda (p zi) (make-ec-point (fp2-mul (ec-point-x p) zi) (fp2-one)))
                     kp (fp2-batched-inv (mapcar #'ec-point-z kp))))
         (arrs (loop for p in kp
                     collect (let ((a (make-array +theta-stack+)))
                               (dotimes (i +theta-stack+) (setf (svref a i) (cons (ec-identity) (ec-identity))))
                               (setf (svref a 0) (cons p (ec-identity)))
                               a)))
         (curves (list (couple-curve-e1 e12) (couple-curve-e2 e12) (couple-curve-e1 e12) (couple-curve-e2 e12)))
         (current 0))
    (destructuring-bind (t11 t12 t21 t22) arrs
      (loop until (= (aref todo current) 1)
            do (incf current)
               (when (>= current +theta-stack+) (return-from %start-chain nil))
               (let* ((prev (aref todo (1- current)))
                      (num-dbls (if (>= prev 16) (floor prev 2) (1- prev))))
                 (loop for arr in arrs for e in curves
                       do (let ((pr (svref arr (1- current))))
                            (setf (svref arr current)
                                  (%gluing-ladder (car pr) (cdr pr) (ec-point-x (car (svref arr 0))) num-dbls e))))
                 (setf (aref todo current) (- prev num-dbls))))
      (let* ((k1-8 (make-couple-point (car (svref t11 current)) (car (svref t12 current))))
             (k2-8 (make-couple-point (car (svref t21 current)) (car (svref t22 current))))
             (first-step (or (%gluing-compute e12 k1-8 k2-8 nil verify) (return-from %start-chain nil)))
             (images (loop for p in points
                           collect (progn
                                     (unless (or (ec-point-zero-p (couple-point-p1 p)) (ec-point-zero-p (couple-point-p2 p)))
                                       (return-from %start-chain nil))
                                     (or (%gluing-eval-point-special-case first-step p nil)
                                         (return-from %start-chain nil)))))
             (q1 (make-array +theta-stack+))
             (q2 (make-array +theta-stack+)))
        (dotimes (i +theta-stack+) (setf (svref q1 i) (theta-point-zero) (svref q2 i) (theta-point-zero)))
        (flet ((bary (arr k) (%bary (car (svref arr k)) (car (svref arr 0)) (cdr (svref arr k)))))
          (setf (svref q1 0) (%gluing-eval-point-bary first-step (bary t11 current) (bary t12 current)
                                                      (%gl-inv-image-k1-8 first-step) t)
                (svref q2 0) (%gluing-eval-point-bary first-step (bary t21 current) (bary t22 current)
                                                      (%gl-inv-image-k2-8 first-step) t))
          (decf (aref todo 0))
          (let ((inv-phi-k1 (theta-invert-point (svref q1 0)))
                (inv-phi-k2 (theta-invert-point (svref q2 0))))
            (setf (svref q1 0) (theta-hadamard (svref q1 0))
                  (svref q2 0) (theta-hadamard (svref q2 0)))
            (loop for j from 1 below current
                  do (setf (svref q1 j) (%gluing-eval-point-bary first-step (bary t11 j) (bary t12 j) inv-phi-k1 nil)
                           (svref q2 j) (%gluing-eval-point-bary first-step (bary t21 j) (bary t22 j) inv-phi-k2 nil))
                     (decf (aref todo j)))))
        (values first-step q1 q2 current images)))))

;;; splitting.rs

(defun %to-product-structure (p)
  (make-theta-point (fp2-add (theta-point-x p) (theta-point-z p)) (fp2-add (theta-point-y p) (theta-point-tt p))
                    (fp2-sub (theta-point-y p) (theta-point-tt p)) (fp2-sub (theta-point-x p) (theta-point-z p))))

(defun %tensor-product-to-couple-point (p)
  (when (theta-product-point-p p)
    (make-couple-point (make-ec-point (theta-point-x p) (theta-point-z p))
                       (make-ec-point (theta-point-x p) (theta-point-y p)))))

(defun %valid-theta-null-point-p (th)
  (let ((xx (fp2-sqr (fp2-sqr (ec-point-x th))))
        (zz (fp2-sqr (fp2-sqr (ec-point-z th)))))
    (not (or (fp2-zero-p (ec-point-x th)) (fp2-zero-p (ec-point-z th)) (fp2= xx zz)))))

(defun %splitting-to-elliptic-product (dual-null-point pts mode)
  "(values couple-curve images) or NIL. MODE is :both, :e1, :e2 or :verify."
  (let ((null (%to-product-structure dual-null-point)))
    (when (theta-has-zero-p null) (return-from %splitting-to-elliptic-product nil))
    (let* ((th1th2 (or (%tensor-product-to-couple-point null) (return-from %splitting-to-elliptic-product nil)))
           (images (loop for p in pts
                         collect (or (%tensor-product-to-couple-point (%to-product-structure p))
                                     (return-from %splitting-to-elliptic-product nil))))
           (e12 (make-couple-curve (ec-curve-init) (ec-curve-init))))
      (when (and (eq mode :verify) (not (%valid-theta-null-point-p (couple-point-p2 th1th2))))
        (return-from %splitting-to-elliptic-product nil))
      (when (member mode '(:both :e1 :verify))
        (multiple-value-bind (e1 m) (ec-theta-to-montgomery (couple-point-p1 th1th2))
          (unless e1 (return-from %splitting-to-elliptic-product nil))
          (setf (couple-curve-e1 e12) e1
                images (mapcar (lambda (img) (make-couple-point (ec-apply-isomorphism (couple-point-p1 img) m)
                                                                (couple-point-p2 img)))
                               images))))
      (when (member mode '(:both :e2))
        (multiple-value-bind (e2 m) (ec-theta-to-montgomery (couple-point-p2 th1th2))
          (unless e2 (return-from %splitting-to-elliptic-product nil))
          (setf (couple-curve-e2 e12) e2
                images (mapcar (lambda (img) (make-couple-point (couple-point-p1 img)
                                                                (ec-apply-isomorphism (couple-point-p2 img) m)))
                               images))))
      (values e12 images))))

;;; chain.rs

(defun %generic-steps (steps codomain q1 q2 todo current pts verify skip-last-check first-reads-dual)
  "The final theta-structure, or NIL. PTS is a vector, updated in place."
  (let ((i 1))
    (loop while (and (>= current 0) (/= (aref todo current) 0))
          do (let ((is-not-step2 (or (/= i 1) first-reads-dual)))
               (loop until (= (aref todo current) 1)
                     do (incf current)
                        (when (>= current +theta-stack+) (return-from %generic-steps nil))
                        (let ((num-dbls (floor (aref todo (1- current)) 2)))
                          (setf (svref q1 current) (ts-double-iter codomain (svref q1 (1- current)) num-dbls)
                                (svref q2 current) (ts-double-iter codomain (svref q2 (1- current)) num-dbls)
                                (aref todo current) (- (aref todo (1- current)) num-dbls))))
               (let ((verify-step (and verify (not (and skip-last-check (= i steps))))))
                 (setf codomain (or (theta-isogeny-compute (svref q1 current) (svref q2 current) is-not-step2 verify-step)
                                    (return-from %generic-steps nil))))
               (dotimes (k (length pts))
                 (setf (svref pts k) (theta-isogeny-eval codomain (svref pts k) is-not-step2)))
               (dotimes (j current)
                 (setf (svref q1 j) (theta-isogeny-eval codomain (svref q1 j) is-not-step2)
                       (svref q2 j) (theta-isogeny-eval codomain (svref q2 j) is-not-step2))
                 (decf (aref todo j)))
               (decf current)
               (incf i)))
    (when (= i (1+ steps)) codomain)))

(defun %chain-core (n e12 ker points mode check-last)
  "(values codomain-structure image-list) or NIL."
  (when (or (< n 2) (> (length points) +theta-max-points+))
    (return-from %chain-core nil))
  (ec-curve-normalize-a24 (couple-curve-e1 e12))
  (ec-curve-normalize-a24 (couple-curve-e2 e12))
  (let ((verify (eq mode :verify))
        (space 1))
    (loop with i = 1 while (< i n) do (incf space) (setf i (* i 2)))
    (when (> space +theta-stack+) (return-from %chain-core nil))
    (let ((todo (make-array +theta-stack+ :initial-element 0)))
      (setf (aref todo 0) n)
      (multiple-value-bind (first-step q1 q2 current images) (%start-chain todo e12 ker points verify)
        (unless first-step (return-from %chain-core nil))
        (let* ((pts (coerce images 'simple-vector))
               (step (make-theta-structure
                      :inv-dual-null-point (theta-invert-point (%gl-codomain first-step))
                      :dbl-data (theta-point-zero)
                      :inv-sqr-null-point (theta-invert-point (theta-to-squared (%gl-codomain first-step)))
                      :precomputation t))
               (codomain (%generic-steps (1- n) step q1 q2 todo (1- current) pts verify (not check-last) nil)))
          (when codomain (values codomain (coerce pts 'list))))))))

(defun theta-chain-compute-and-eval (n e12 ker points mode)
  "Evaluate the (2^N,2^N)-isogeny with kernel KER (a theta-kernel of 2^(N+2)-torsion
couple points) on E12 at POINTS (couple points with one coordinate zero).
(values codomain-couple-curve images) or NIL. Normalizes E12's a24 caches in place."
  (multiple-value-bind (codomain pts) (%chain-core n e12 ker points mode nil)
    (when codomain
      (%splitting-to-elliptic-product (ts-dual-null-point codomain) pts mode))))
