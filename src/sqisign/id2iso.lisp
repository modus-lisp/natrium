;;;; sqisign/id2iso.lisp — the ideal-to-isogeny translation (Qlapoty method)
;;;; and its helpers: sqisign-rs 0.6.1 src/id2iso (mod.rs params.rs) and the
;;;; level I action matrices of precomp/p324_3.rs.  Statement for statement.
;;;; EC-BASIS is immutable here, so the Rust functions that update a basis in
;;;; place return the new basis instead.

(in-package #:natrium.sqisign)

(export '(e0-actions *e0-actions* make-e0-actions-level1 e0-basis-even
          matrix-application-even-basis endomorphism-action-matrix endomorphism-application-even-basis
          kernel-dlogs-to-ideal-even change-of-basis-matrix-tate change-of-basis-matrix-tate-invert
          ideal-to-isogeny-qlapoty arbitrary-isogeny-evaluation))

(defclass e0-actions ()
  ((i :initarg :i :reader e0-action-i)
   (j :initarg :j :reader e0-action-j)
   (gen2 :initarg :gen2 :reader e0-action-gen2)
   (gen3 :initarg :gen3 :reader e0-action-gen3)
   (gen4 :initarg :gen4 :reader e0-action-gen4))
  (:documentation "The action of O0's generators on the basis of E0[2^f] (2x2 matrices mod 2^f)."))

;; precomp/p324_3.rs: entries [[a(P0) a(Q0)] [b(P0) b(Q0)]], 41-byte little-endian integers
(defparameter +e0-action-ints+
  '((:i #xaa13b93638dd194fd68b1539d6abf5d9b354d65dc452cb133526024d24f509054322beb5e60469e6d #x72880b5ef20ea83fdea5ca9028ef5f98c46323737ad5faaee70a53f7c91113c33ec69680df262c1ba #x6f28bcabec2b4a7959ccb5ba67dfe600d895b73a5d9601a7872106a16d914e980822b261335eac3c7 #x55ec46c9c722e6b02974eac629540a264cab29a23bad34eccad9fdb2db0af6fabcdd414a19fb96193)
    (:j #x2a13b93638dd194fd68b1539d6abf5d9b354d65dc452cb133526024d24f509054322beb5e60469e6d #x63d020c6e13403648bee4dc2f68bf0fc512455097910ac33325a768893a1516f3f18550703c8adda8 #xef28bcabec2b4a7959ccb5ba67dfe600d895b73a5d9601a7872106a16d914e980822b261335eac3c7 #xd5ec46c9c722e6b02974eac629540a264cab29a23bad34eccad9fdb2db0af6fabcdd414a19fb96193)
    (:gen2 #xaa13b93638dd194fd68b1539d6abf5d9b354d65dc452cb133526024d24f509054322beb5e60469e6d #x72880b5ef20ea83fdea5ca9028ef5f98c46323737ad5faaee70a53f7c91113c33ec69680df262c1ba #x6f28bcabec2b4a7959ccb5ba67dfe600d895b73a5d9601a7872106a16d914e980822b261335eac3c7 #x55ec46c9c722e6b02974eac629540a264cab29a23bad34eccad9fdb2db0af6fabcdd414a19fb96193)
    (:gen3 #x6a13b93638dd194fd68b1539d6abf5d9b354d65dc452cb133526024d24f509054322beb5e60469e6d #x6b2c1612e9a155d2354a0c298fbda84a8ac3bc3e79f353710cb265402e5932993eef75c3f1776cfb1 #x2f28bcabec2b4a7959ccb5ba67dfe600d895b73a5d9601a7872106a16d914e980822b261335eac3c7 #x95ec46c9c722e6b02974eac629540a264cab29a23bad34eccad9fdb2db0af6fabcdd414a19fb96193)
    (:gen4 #x400000000000000000000000000000000000000000000000000000000000000000000000000000000 #x956eabfde7e1992ee8479e670e9e64c686286686f98320cf2dd0fa934fa70b311832ad4399bb2642b #x800000000000000000000000000000000000000000000000000000000000000000000000000000000 #xc00000000000000000000000000000000000000000000000000000000000000000000000000000001)))

(defun make-e0-actions-level1 ()
  (flet ((mat (key)
           (apply #'m2 (mapcar (lambda (v) (ibz-from-le-bytes (integer->le-bytes v 41)))
                               (cdr (assoc key +e0-action-ints+))))))
    (make-instance 'e0-actions :i (mat :i) :j (mat :j) :gen2 (mat :gen2) :gen3 (mat :gen3) :gen4 (mat :gen4))))

(defvar *e0-actions* nil "The level I action matrices, built on first use.")
(defun %act () (or *e0-actions* (setf *e0-actions* (make-e0-actions-level1))))

(defun e0-basis-even ()
  "BASIS_EVEN: (P0, Q0, P0 - Q0) of E0[2^f]."
  (make-ec-basis (ec-point-from-x *e0-basis-px*) (ec-point-from-x *e0-basis-qx*) (ec-point-from-x *e0-basis-pmqx*)))

(defun matrix-application-even-basis (bas e mat f last-point)
  "The basis ([a]P+[b]Q, [c]P+[d]Q, ...) for MAT = [[a c] [b d]], or NIL.  MAT is reduced mod 2^F in place."
  (let ((pow-two (ibz-mul-2exp (ibz-one) f)))
    (dotimes (i 2) (dotimes (j 2) (setf (aref mat i j) (ibz-modulo (aref mat i j) pow-two))))
    (let* ((p (or (ec-biscalar-mul (ibz-value (aref mat 0 0)) (ibz-value (aref mat 1 0)) f bas e)
                  (return-from matrix-application-even-basis nil)))
           (q (or (ec-biscalar-mul (ibz-value (aref mat 0 1)) (ibz-value (aref mat 1 1)) f bas e)
                  (return-from matrix-application-even-basis nil)))
           (pmq (if last-point
                    (let ((d0 (ibz-modulo (ibz-sub (aref mat 0 0) (aref mat 0 1)) pow-two))
                          (d1 (ibz-modulo (ibz-sub (aref mat 1 0) (aref mat 1 1)) pow-two)))
                      (or (ec-biscalar-mul (ibz-value d0) (ibz-value d1) f bas e)
                          (return-from matrix-application-even-basis nil)))
                    (ec-basis-pmq bas))))
      (make-ec-basis p q pmq))))

(defun endomorphism-action-matrix (theta f alg act)
  (let ((two-e (ibz-mul-2exp (ibz-one) f)))
    (multiple-value-bind (coeffs content) (qelem-make-primitive theta (quat-alg-o0 alg))
      (dotimes (i 4) (setf (svref coeffs i) (ibz-modulo (svref coeffs i) two-e)))
      (let ((content (ibz-modulo content two-e))
            (mat (m2-zero))
            (gens (list (e0-action-gen2 act) (e0-action-gen3 act) (e0-action-gen4 act))))
        (dotimes (i 2 mat)
          (setf (aref mat i i) (ibz-add (aref mat i i) (svref coeffs 0)))
          (dotimes (j 2)
            (loop for g in gens for k from 1
                  do (let ((tmp (ibz-mul (aref g i j) (svref coeffs k))))
                       (setf (aref mat i j) (ibz-modulo (ibz-add (aref mat i j) tmp) two-e))))
            (setf (aref mat i j) (ibz-modulo (ibz-mul (aref mat i j) content) two-e))))))))

(defun endomorphism-application-even-basis (bas e theta f last-point alg act)
  (matrix-application-even-basis bas e (endomorphism-action-matrix theta f alg act) f last-point))

(defun kernel-dlogs-to-ideal-even (vec2 f alg act)
  "KernelToIdeal: (values ideal split), or NIL."
  (let* ((two-pow (ibz-mul-2exp (ibz-one) f))
         (mat (m2 (svref vec2 0) (ibz-zero) (svref vec2 1) (ibz-zero)))
         (v (m2-eval (e0-action-j act) vec2)))
    (setf (aref mat 0 1) (svref v 0) (aref mat 1 1) (svref v 1))
    (setf v (m2-eval (e0-action-gen4 act) vec2))
    (setf (aref mat 0 1) (ibz-modulo (ibz-add (aref mat 0 1) (svref v 0)) two-pow)
          (aref mat 1 1) (ibz-modulo (ibz-add (aref mat 1 1) (svref v 1)) two-pow))
    (multiple-value-bind (inv ok) (m2-inv-mod mat two-pow)
      (unless ok (return-from kernel-dlogs-to-ideal-even nil))
      (let ((v (m2-eval inv (m2-eval (e0-action-i act) vec2))))
        (setf v (v2 (ibz-modulo (svref v 0) two-pow) (ibz-modulo (svref v 1) two-pow)))
        (let ((gen (qelem-set 2 0 -2 0 0)) split)
          (setf (svref (qelem-coord gen) 0) (ibz-add (ibz-add (svref v 0) (svref v 0)) (svref v 1))
                (svref (qelem-coord gen) 2) (ibz-add (svref v 1) (svref v 1))
                (svref (qelem-coord gen) 3) (svref v 1))
          (dotimes (i 4) (sb! (svref (qelem-coord gen) i) (+ f 10)))
          (let ((split-test (qelem-mul gen (qelem-set 1 1 1 0 0) alg)))
            (multiple-value-bind (prim n) (qelem-make-primitive split-test (quat-alg-o0 alg))
              (declare (ignore prim))
              (if (not (ibz-odd-p n))
                  (progn
                    (setf (qelem-coord split-test) (v4-scalar-div (qelem-coord split-test) n))
                    (setf gen split-test
                          split (qelem-set 1 1 -1 0 0)
                          two-pow (ibz-mul-2exp (ibz-one) (1- f))))
                  (setf split (qelem-set 1 1 0 0 0)))))
          (let ((ideal (qideal-create-o0-pow-two gen two-pow alg)))
            (when ideal (values ideal split))))))))

(defun %mat-from-dlogs (d)
  "D = (r1 r2 s1 s2) as integers: [[r1 s1] [r2 s2]] with from_digits bounds (6 words)."
  (flet ((z (x) (ibz-from-bits x (* 64 6))))
    (destructuring-bind (r1 r2 s1 s2) d (m2 (z r1) (z s1) (z r2) (z s2)))))

(defun change-of-basis-matrix-tate (b1 b2 e f)
  (let ((d (ec-dlog-2-tate b2 b1 e f))) (when d (%mat-from-dlogs d))))

(defun change-of-basis-matrix-tate-invert (b1 b2 e f)
  (let ((d (ec-dlog-2-tate b1 b2 e f)))
    (when d
      (let* ((m (%mat-from-dlogs d))
             (r1 (ibz-copy (aref m 0 0))) (s1 (ibz-copy (aref m 0 1)))
             (r2 (ibz-copy (aref m 1 0))) (s2 (ibz-copy (aref m 1 1))))
        (ibz-invmat r1 r2 s1 s2 f)
        (m2 r1 s1 r2 s2)))))

(defun ideal-to-isogeny-qlapoty (ideal alg act rng)
  "(values codomain basis beta1 d1) or NIL."
  (let ((f +two-adic-exponent+) (used (quat-alg-qlapoty-used-power-of-two alg)))
    (multiple-value-bind (beta1 d1 theta) (qlapoty ideal alg rng)
      (unless beta1 (return-from ideal-to-isogeny-qlapoty nil))
      (let* ((two-e (ibz-mul-2exp (ibz-one) f))
             (d1-inv (or (ibz-invmod d1 two-e) (return-from ideal-to-isogeny-qlapoty nil)))
             (e0 (ec-curve-init))
             (basis-even (e0-basis-even))
             (basis-temp (or (endomorphism-application-even-basis basis-even e0 (qelem-scalar-mul theta d1-inv) f nil alg act)
                             (return-from ideal-to-isogeny-qlapoty nil)))
             (ker (theta-kernel-from-bases basis-temp basis-even))
             (e0e0 (make-couple-curve (copy-ec-curve e0) (copy-ec-curve e0)))
             (basis-temp (or (endomorphism-application-even-basis basis-even e0 (qelem-scalar-mul beta1 d1-inv) f t alg act)
                             (return-from ideal-to-isogeny-qlapoty nil)))
             (push (list (make-couple-point (ec-basis-p basis-temp) (ec-identity))
                         (make-couple-point (ec-basis-q basis-temp) (ec-identity))
                         (make-couple-point (ec-basis-pmq basis-temp) (ec-identity)))))
        (multiple-value-bind (codomain images) (theta-chain-compute-and-eval used e0e0 ker push :e2)
          (unless codomain (return-from ideal-to-isogeny-qlapoty nil))
          (values (couple-curve-e2 codomain)
                  (make-ec-basis (couple-point-p2 (first images)) (couple-point-p2 (second images))
                                 (couple-point-p2 (third images)))
                  beta1 d1))))))

(defun arbitrary-isogeny-evaluation (ideal alg act rng)
  "(values codomain basis) or NIL."
  (multiple-value-bind (codomain basis) (ideal-to-isogeny-qlapoty ideal alg act rng)
    (when codomain (values codomain basis))))
