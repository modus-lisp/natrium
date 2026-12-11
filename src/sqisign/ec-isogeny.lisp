;;;; sqisign/ec-isogeny.lisp — 4-isogenies, chains of 2-isogenies, and the
;;;; canonical Montgomery model from a 4-torsion point: sqisign-verify's
;;;; ec/isogeny.rs and ec/normalize.rs (the non-`compact` parts).

(in-package #:natrium.sqisign)

(export '(iso-xisog-4 iso-xeval-4 iso-isogeny-2chain-from ec-change-coord-a ec-change-coord-b ec-change-coord-c ec-change-coord-d make-ec-change-coord
          ec-change-coord ec-apply-isomorphism ec-theta-to-montgomery ec-normalize-montgomery))

(defun iso-xisog-4 (p)
  "(values kernel-constants a24) for the 4-isogeny with kernel <P>."
  (let* ((t1 (fp2-sqr (ec-point-x p)))
         (t2 (fp2-sqr (ec-point-z p)))
         (t3 (fp2-add t2 t1))
         (t4 (fp2-sub t2 t1))
         (a24 (make-ec-point (fp2-mul t3 t4) (fp2-sqr t2)))
         (k2 (fp2-add (ec-point-x p) (ec-point-z p)))
         (k1 (fp2-sub (ec-point-x p) (ec-point-z p)))
         (t2 (fp2-add t2 t2))
         (k0 (fp2-add t2 t2)))
    (values (vector k0 k1 k2) a24)))

(defun iso-xeval-4 (q kps)
  (let* ((t0 (fp2-add (ec-point-x q) (ec-point-z q)))
         (t1 (fp2-sub (ec-point-x q) (ec-point-z q)))
         (rx (fp2-mul t0 (svref kps 1)))
         (rz (fp2-mul t1 (svref kps 2)))
         (t0 (fp2-mul (fp2-mul t0 t1) (svref kps 0)))
         (t1 (fp2-sqr (fp2-add rx rz)))
         (rz (fp2-sqr (fp2-sub rx rz)))
         (rx (fp2-add t0 t1))
         (t0 (fp2-sub t0 rz)))
    (make-ec-point (fp2-mul rx t1) (fp2-mul rz t0))))

(defconstant +iso-stack+ 16)

(defun iso-isogeny-2chain-from (curve kernel length)
  "The codomain of the 2^LENGTH-isogeny (LENGTH even) with kernel <KERNEL> on
   CURVE, in canonical Montgomery form, or NIL for a bad kernel.  Walks the
   chain of 4-isogenies with the reference's balanced split stack."
  (when (or (oddp length) (zerop length)) (return-from iso-isogeny-2chain-from nil))
  (let* ((domain (ec-curve-normalize-a24 (copy-ec-curve curve)))
         (a24 (ec-curve-a24 domain))
         (splits (make-array +iso-stack+ :initial-element (ec-identity)))
         (todo (make-array +iso-stack+ :initial-element 0))
         (current 0))
    (setf (svref splits 0) kernel (svref todo 0) length)
    (dotimes (j (1- (floor length 2)))
      (loop until (= (svref todo current) 2)
            do (incf current)
               (when (>= current +iso-stack+) (return-from iso-isogeny-2chain-from nil))
               (setf (svref splits current) (svref splits (1- current)))
               (let* ((prev (svref todo (1- current)))
                      (num-dbls (+ (* (floor prev 4) 2) (mod prev 2))))
                 (setf (svref todo current) (- prev num-dbls))
                 (loop repeat num-dbls
                       do (setf (svref splits current) (xdbl-a24 (svref splits current) a24 nil)))))
      (when (= j 0)
        ;; input validation: order exactly 4, and not above (0, 0)
        (unless (ec-point-four-torsion-p (svref splits current) domain)
          (return-from iso-isogeny-2chain-from nil))
        (when (fp2-zero-p (ec-point-x (xdbl-a24 (svref splits current) a24 nil)))
          (return-from iso-isogeny-2chain-from nil)))
      (multiple-value-bind (kps next-a24) (iso-xisog-4 (svref splits current))
        (setf a24 next-a24)
        (dotimes (i current)
          (setf (svref splits i) (iso-xeval-4 (svref splits i) kps))
          (decf (svref todo i) 2)))
      (decf current))
    ;; the last kernel point must have order 4 and not lie above (0, 0)
    (let* ((last (svref splits 0))
           (tt (xdbl-a24 last a24 nil))
           (cur (ec-curve-from-a24 a24)))
      (when (or (not (ec-point-two-torsion-p tt cur)) (fp2-zero-p (ec-point-x tt)))
        (return-from iso-isogeny-2chain-from nil))
      (values (ec-theta-to-montgomery last)))))

;;; --- normalisation (ec/normalize.rs) -----------------------------------------

(defstruct (ec-change-coord (:constructor make-ec-change-coord (a b c d)))
  a b c d)

(defun ec-apply-isomorphism (p m)
  (make-ec-point (fp2-add (fp2-mul (ec-point-x p) (ec-change-coord-a m))
                          (fp2-mul (ec-point-z p) (ec-change-coord-b m)))
                 (fp2-add (fp2-mul (ec-point-x p) (ec-change-coord-c m))
                          (fp2-mul (ec-point-z p) (ec-change-coord-d m)))))

(defun %montgomery-coefficient (x z)
  (let* ((xx (fp2-sqr (fp2-sqr x)))
         (zz (fp2-sqr (fp2-sqr z)))
         (sum (fp2-add xx zz)))
    (make-ec-point (fp2-add sum sum) (fp2-sub xx zz))))

(defun %find-max-coefficient (list)
  "(values max index): the reference's FP2< maximum, first index on ties."
  (let ((max (first list)) (index 0))
    (loop for item in (rest list) for i from 1
          when (fp2< max item) do (setf max item index i))
    (values max index)))

(defun ec-theta-to-montgomery (th)
  "(values curve change-of-coordinates) for the canonical Montgomery model of
   the curve whose 4-torsion theta point is TH, or NIL."
  (let* ((x (ec-point-x th)) (z (ec-point-z th))
         (ma (fp2-neg x)) (mb (fp2-neg z))
         (ia (fp2-mul-by-i x nil)) (ib (fp2-mul-by-i z nil))
         (mont1 (%montgomery-coefficient x z))
         (mont2 (%montgomery-coefficient (fp2-add x z) (fp2-sub x z)))
         (mont3 (%montgomery-coefficient (fp2-add ia z) (fp2-add x ib)))
         (dens (fp2-batched-inv (list (ec-point-z mont1) (ec-point-z mont2) (ec-point-z mont3)))))
    (when (fp2-zero-p (first dens)) (return-from ec-theta-to-montgomery nil))
    (let* ((a1 (fp2-mul (ec-point-x mont1) (first dens)))
           (a2 (fp2-mul (ec-point-x mont2) (second dens)))
           (a3 (fp2-mul (ec-point-x mont3) (third dens))))
      (multiple-value-bind (a-max max)
          (%find-max-coefficient (list a1 a2 a3 (fp2-neg a1) (fp2-neg a2) (fp2-neg a3)))
        (let ((curve (ec-curve-init)))
          (setf (ec-curve-a curve) a-max)
          (ec-curve-normalize-curve-and-a24 curve)
          ;; 0: [ b,  a;  b, -a]   1: [-a,  b;  b, -a]   2: [ia, ib; -b,  a]
          ;; 3: [ b,  a; -b,  a]   4: [-a,  b; -b,  a]   5: [ia, ib;  b, -a]
          (flet ((is (&rest set) (member max set)))
            (let ((a (cond ((is 2 5) ia) ((is 1 4) ma) (t z)))
                  (b (cond ((is 2 5) ib) ((is 1 4) z) (t x)))
                  (c (if (is 2 3 4) mb z))
                  (d (if (is 0 1 5) ma x)))
              (values curve (make-ec-change-coord a b c d)))))))))

(defun ec-normalize-montgomery (four-torsion &optional basis)
  "(values curve basis') moved to the canonical model given by FOUR-TORSION, or NIL."
  (multiple-value-bind (curve m) (ec-theta-to-montgomery four-torsion)
    (when curve
      (values curve
              (and basis
                   (make-ec-basis (ec-apply-isomorphism (ec-basis-p basis) m)
                                  (ec-apply-isomorphism (ec-basis-q basis) m)
                                  (ec-apply-isomorphism (ec-basis-pmq basis) m)))))))
