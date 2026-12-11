;;;; sqisign/ec.lisp — Montgomery curves over GF(p^2) in x-only projective
;;;; coordinates: sqisign-verify's ec/mod.rs, ec/curve.rs and ec/point.rs.
;;;;
;;;; Formulas are transcribed operation for operation, so even the projective
;;;; representatives match the Rust code (and any later decision on them).
;;;; Points are immutable; a curve is mutable, as `&mut EcCurve` is in Rust,
;;;; because normalising its cached A24 is visible to the caller.  Scalars that
;;;; Rust keeps as u64 limb slices are non-negative integers here; where the
;;;; Rust code wraps at its slice width, the width is passed explicitly.

(in-package #:natrium.sqisign)

(export '(ec-point make-ec-point ec-point-x ec-point-z ec-identity ec-point-from-x
          ec-curve make-ec-curve ec-curve-a ec-curve-c ec-curve-a24 ec-curve-a24-normalized-p
          copy-ec-curve ec-basis make-ec-basis ec-basis-p ec-basis-q ec-basis-pmq
          ec-curve-init ec-curve-from-a ec-curve-verify-a ec-curve-normalize ec-curve-ac-to-a24
          ec-curve-from-a24 ec-curve-normalize-a24 ec-curve-normalize-curve-and-a24 ec-curve-j-inv
          ec-point-zero-p ec-point-has-zero-coordinate-p ec-point= ec-point-normalize
          ec-point-two-torsion-p ec-point-four-torsion-p
          xdbl-e0 xdbl xdbl-a24 xadd xdbladd ec-dbl ec-dbl-iter ec-dbl-iter-basis
          test-point-order-twof test-basis-order-twof ec-mul ec-ladder3pt ec-biscalar-mul
          ec-biscalar-mul-verif ec-points-to-bary-coordinates))

;;; --- types ------------------------------------------------------------------

(defstruct (ec-point (:constructor make-ec-point (x z)))
  (x nil :type fp2 :read-only t)
  (z nil :type fp2 :read-only t))

(defun ec-identity () (make-ec-point (fp2-one) (fp2-zero)))
(defun ec-point-from-x (x) (make-ec-point x (fp2-one)))

(defstruct (ec-curve (:constructor make-ec-curve
                         (&key (a (fp2-zero)) (c (fp2-one)) (a24 (ec-identity)) (a24-normalized-p nil))))
  a c a24 a24-normalized-p)

(defstruct (ec-basis (:constructor make-ec-basis (p q pmq)) (:predicate nil))
  (p nil :type ec-point :read-only t)
  (q nil :type ec-point :read-only t)
  (pmq nil :type ec-point :read-only t))

;;; --- curves (ec/curve.rs) ---------------------------------------------------

(defun ec-curve-init () (make-ec-curve))

(defun ec-curve-verify-a (a)
  (let ((two (fp2-from-small 2)))
    (not (or (fp2= a two) (fp2= a (fp2-neg two))))))

(defun ec-curve-from-a (a)
  (when (ec-curve-verify-a a) (make-ec-curve :a a)))

(defun ec-curve-normalize (e)
  (let ((c-inv (fp2-inv (ec-curve-c e))))
    (setf (ec-curve-a e) (fp2-mul (ec-curve-a e) c-inv)
          (ec-curve-c e) (fp2-one))
    e))

(defun ec-curve-ac-to-a24 (e)
  (if (ec-curve-a24-normalized-p e)
      (ec-curve-a24 e)
      (let* ((z (fp2-add (ec-curve-c e) (ec-curve-c e)))
             (x (fp2-add (ec-curve-a e) z)))
        (make-ec-point x (fp2-add z z)))))

(defun ec-curve-from-a24 (a24)
  (let* ((a (fp2-add (ec-point-x a24) (ec-point-x a24)))
         (a (fp2-sub a (ec-point-z a24)))
         (a (fp2-add a a)))
    (make-ec-curve :a a :c (ec-point-z a24))))

(defun ec-curve-normalize-a24 (e)
  (unless (ec-curve-a24-normalized-p e)
    (let* ((a24 (ec-curve-ac-to-a24 e))
           (z-inv (fp2-inv (ec-point-z a24))))
      (setf (ec-curve-a24 e) (make-ec-point (fp2-mul (ec-point-x a24) z-inv) (fp2-one))
            (ec-curve-a24-normalized-p e) t)))
  e)

(defun ec-curve-normalize-curve-and-a24 (e)
  (unless (fp2-one-p (ec-curve-c e)) (ec-curve-normalize e))
  (unless (ec-curve-a24-normalized-p e)
    (setf (ec-curve-a24 e) (make-ec-point (fp2-half (fp2-half (fp2-add-one (fp2-add-one (ec-curve-a e)))))
                                          (fp2-one))
          (ec-curve-a24-normalized-p e) t))
  e)

(defun ec-curve-j-inv (e)
  (let* ((c2 (fp2-sqr (ec-curve-c e)))
         (a2 (fp2-sqr (ec-curve-a e)))
         (t0 (fp2-sub (fp2-sub a2 (fp2-add c2 c2)) c2))
         (den (fp2-mul (fp2-sub t0 c2) (fp2-sqr c2)))
         (tt (fp2-add (fp2-add t0 t0) (fp2-add t0 t0)))
         (num (fp2-mul tt (fp2-sqr tt)))
         (num (fp2-add (fp2-add num num) (fp2-add num num))))
    (fp2-mul num (fp2-inv den))))

;;; --- points (ec/point.rs) ---------------------------------------------------

(defun ec-point-zero-p (p) (fp2-zero-p (ec-point-z p)))
(defun ec-point-has-zero-coordinate-p (p)
  (or (fp2-zero-p (ec-point-x p)) (fp2-zero-p (ec-point-z p))))

(defun ec-point= (p q)
  (let ((lz (ec-point-zero-p p)) (rz (ec-point-zero-p q)))
    (or (and lz rz)
        (and (not lz) (not rz)
             (fp2= (fp2-mul (ec-point-x p) (ec-point-z q)) (fp2-mul (ec-point-z p) (ec-point-x q)))))))

(defun ec-point-normalize (p)
  (make-ec-point (fp2-mul (ec-point-x p) (fp2-inv (ec-point-z p))) (fp2-one)))

(defun ec-point-two-torsion-p (p e)
  (let* ((x (ec-point-x p)) (z (ec-point-z p))
         (t0 (fp2-sqr (fp2-add x z)))
         (t1 (fp2-sqr (fp2-sub x z)))
         (t2 (fp2-mul (fp2-sub t0 t1) (ec-curve-a e)))
         (t1 (fp2-mul (fp2-add t0 t1) (ec-curve-c e)))
         (t1 (fp2-add t1 t1))
         (t0 (fp2-add t1 t2)))
    (and (not (ec-point-zero-p p)) (or (fp2-zero-p x) (fp2-zero-p t0)))))

(defun ec-point-four-torsion-p (p e)
  (ec-point-two-torsion-p (xdbl-a24 p (ec-curve-a24 e) (ec-curve-a24-normalized-p e)) e))

(defun xdbl-e0 (p)
  (let* ((t0 (fp2-sqr (fp2-add (ec-point-x p) (ec-point-z p))))
         (t1 (fp2-sqr (fp2-sub (ec-point-x p) (ec-point-z p))))
         (t2 (fp2-sub t0 t1))
         (t1 (fp2-add t1 t1)))
    (make-ec-point (fp2-mul t0 t1) (fp2-mul (fp2-add t1 t2) t2))))

(defun xdbl (p ac)
  "x([2]P) on (A : C) given as the point AC = (A : C)."
  (let* ((t0 (fp2-sqr (fp2-add (ec-point-x p) (ec-point-z p))))
         (t1 (fp2-sqr (fp2-sub (ec-point-x p) (ec-point-z p))))
         (t2 (fp2-sub t0 t1))
         (t3 (fp2-add (ec-point-z ac) (ec-point-z ac)))
         (t1 (fp2-mul t1 t3))
         (t1 (fp2-add t1 t1))
         (x (fp2-mul t0 t1))
         (t0 (fp2-add (fp2-mul (fp2-add t3 (ec-point-x ac)) t2) t1)))
    (make-ec-point x (fp2-mul t0 t2))))

(defun xdbl-a24 (p a24 a24-normalized-p)
  (let* ((t0 (fp2-sqr (fp2-add (ec-point-x p) (ec-point-z p))))
         (t1 (fp2-sqr (fp2-sub (ec-point-x p) (ec-point-z p))))
         (t2 (fp2-sub t0 t1))
         (t1 (if a24-normalized-p t1 (fp2-mul t1 (ec-point-z a24))))
         (x (fp2-mul t0 t1))
         (t0 (fp2-add (fp2-mul t2 (ec-point-x a24)) t1)))
    (make-ec-point x (fp2-mul t0 t2))))

(defun xadd (p q pq)
  (let* ((t0 (fp2-add (ec-point-x p) (ec-point-z p)))
         (t1 (fp2-sub (ec-point-x p) (ec-point-z p)))
         (t2 (fp2-add (ec-point-x q) (ec-point-z q)))
         (t3 (fp2-sub (ec-point-x q) (ec-point-z q)))
         (t0 (fp2-mul t0 t3))
         (t1 (fp2-mul t1 t2))
         (t2 (fp2-sqr (fp2-add t0 t1)))
         (t3 (fp2-sqr (fp2-sub t0 t1))))
    (make-ec-point (fp2-mul (ec-point-z pq) t2) (fp2-mul (ec-point-x pq) t3))))

(defun xdbladd (p q pq a24 a24-normalized-p)
  "(values x([2]P) x(P+Q)) given x(P-Q) = PQ."
  (let* ((t0 (fp2-add (ec-point-x p) (ec-point-z p)))
         (t1 (fp2-sub (ec-point-x p) (ec-point-z p)))
         (rx (fp2-sqr t0))
         (t2 (fp2-sub (ec-point-x q) (ec-point-z q)))
         (sx (fp2-add (ec-point-x q) (ec-point-z q)))
         (t0 (fp2-mul t0 t2))
         (rz (fp2-sqr t1))
         (t1 (fp2-mul t1 sx))
         (t2 (fp2-sub rx rz))
         (rz (if a24-normalized-p rz (fp2-mul rz (ec-point-z a24))))
         (rx (fp2-mul rx rz))
         (sx-tmp (fp2-mul (ec-point-x a24) t2))
         (sz (fp2-sub t0 t1))
         (rz (fp2-add rz sx-tmp))
         (sx (fp2-add t0 t1))
         (rz (fp2-mul rz t2))
         (sz (fp2-mul (fp2-sqr sz) (ec-point-x pq)))
         (sx (fp2-mul (fp2-sqr sx) (ec-point-z pq))))
    (values (make-ec-point rx rz) (make-ec-point sx sz))))

(defun ec-dbl (p e)
  (if (ec-curve-a24-normalized-p e)
      (xdbl-a24 p (ec-curve-a24 e) t)
      (xdbl p (make-ec-point (ec-curve-a e) (ec-curve-c e)))))

(defun ec-dbl-iter (p n e)
  "x([2^N]P); normalises E's A24 (visibly) when N > 50."
  (if (zerop n)
      p
      (progn
        (when (> n 50) (ec-curve-normalize-a24 e))
        (let ((res (ec-dbl p e)))
          (loop repeat (1- n) do (setf res (ec-dbl res e)))
          res))))

(defun ec-dbl-iter-basis (b n e)
  (make-ec-basis (ec-dbl-iter (ec-basis-p b) n e)
                 (ec-dbl-iter (ec-basis-q b) n e)
                 (ec-dbl-iter (ec-basis-pmq b) n e)))

(defun test-point-order-twof (p e tt)
  "True if P has order exactly 2^TT on E (E is not modified)."
  (let ((curve (copy-ec-curve e)))
    (and (not (ec-point-zero-p p))
         (let ((test (ec-dbl-iter p (1- tt) curve)))
           (and (not (ec-point-zero-p test))
                (ec-point-zero-p (ec-dbl test curve)))))))

(defun test-basis-order-twof (b e tt)
  (and (test-point-order-twof (ec-basis-p b) e tt)
       (test-point-order-twof (ec-basis-q b) e tt)
       (test-point-order-twof (ec-basis-pmq b) e tt)))

(defun ec-mul (p k kbits e)
  "x([K]P) by the Montgomery ladder over the low KBITS bits of K."
  (when (> kbits 50) (ec-curve-normalize-a24 e))
  (let ((a24 (ec-curve-ac-to-a24 e))
        (a24n (ec-curve-a24-normalized-p e))
        (r0 (ec-identity)) (r1 p) (prevbit 0))
    (loop for i from (1- kbits) downto 0
          do (let ((bit (ldb (byte 1 i) k)))
               (unless (= bit prevbit) (rotatef r0 r1))
               (setf prevbit bit)
               (multiple-value-setq (r0 r1) (xdbladd r0 r1 p a24 a24n))))
    (if (= prevbit 1) r1 r0)))

(defun ec-ladder3pt (m nwords p q pq e)
  "x(P + [M]Q) given x(P - Q) = PQ, over all 64*NWORDS bits of M (low first);
   NIL unless E's A24 is normalised with Z = 1 and PQ has no zero coordinate."
  (when (and (ec-curve-a24-normalized-p e) (fp2-one-p (ec-point-z (ec-curve-a24 e)))
             (not (ec-point-has-zero-coordinate-p pq)))
    (let ((x0 q) (x1 p) (x2 pq) (a24 (ec-curve-a24 e)))
      (dotimes (i (* 64 nwords) x1)
        (let ((swap (zerop (ldb (byte 1 i) m))))
          (when swap (rotatef x1 x2))
          (multiple-value-setq (x0 x1) (xdbladd x0 x1 x2 a24 t))
          (when swap (rotatef x1 x2)))))))

(defun ec-biscalar-mul (sp sq kbits pq e)
  "x([SP]P + [SQ]Q) for the basis PQ = (P, Q, P-Q), or NIL."
  (cond ((fp2-zero-p (ec-point-z (ec-basis-pmq pq))) nil)
        ((= kbits 1)
         (when (and (ec-point-two-torsion-p (ec-basis-p pq) e)
                    (ec-point-two-torsion-p (ec-basis-q pq) e)
                    (ec-point-two-torsion-p (ec-basis-pmq pq) e))
           (let* ((bp (oddp sp)) (bq (oddp sq))
                  (t0 (if bq (ec-basis-q pq) (ec-identity)))
                  (t1 (if bq (ec-basis-pmq pq) (ec-basis-p pq))))
             (if bp t1 t0))))
        (t (let ((c (copy-ec-curve e)))
             (unless (fp2-zero-p (ec-curve-a c)) (ec-curve-normalize-a24 c))
             (xdblmul (ec-basis-p pq) sp (ec-basis-q pq) sq (ec-basis-pmq pq) kbits c)))))

(defun xdblmul (p k-in q l-in pq kbits curve)
  "The constant-time double-scalar ladder (point.rs xdblmul), recoding step for step."
  (when (or (ec-point-has-zero-coordinate-p p) (ec-point-has-zero-coordinate-p q)
            (ec-point-has-zero-coordinate-p pq))
    (return-from xdblmul nil))
  (let* ((n (max 1 (ceiling kbits 64)))
         (mask (1- (ash 1 kbits)))
         (k (logand (ldb (byte (* 64 n) 0) k-in) mask))
         (l (logand (ldb (byte (* 64 n) 0) l-in) mask))
         (bitk0 (logand k 1)) (bitl0 (logand l 1))
         (sigma0 (logxor bitk0 1)) (sigma1 (logxor bitl0 1))
         (evens (+ sigma0 sigma1)))
    ;; sigma from the parities
    (if (oddp evens)
        nil
        (setf sigma0 0 sigma1 1))
    ;; even scalars become k - 1, l - 1 modulo 2^kbits
    (let ((kt (if (= bitk0 1) k (logand (- k 1) mask)))
          (lt (if (= bitl0 1) l (logand (- l 1) mask)))
          (r (make-array (* 2 kbits) :element-type 'bit))
          (pre-sigma 0))
      (dotimes (i kbits)
        (unless (zerop (logxor sigma0 pre-sigma)) (rotatef kt lt))
        (multiple-value-bind (bs1-ip1 bs2-ip1)
            (if (= i (1- kbits))
                (values 0 0)
                (multiple-value-prog1 (values (logand kt 1) (logand lt 1))
                  (setf kt (ash kt -1) lt (ash lt -1))))
          (let ((bs1-i (logand kt 1)) (bs2-i (logand lt 1)))
            (setf (aref r (* 2 i)) (logxor bs1-i bs1-ip1)
                  (aref r (1+ (* 2 i))) (logxor bs2-i bs2-ip1))
            (setf pre-sigma sigma0)
            (when (= 1 (aref r (1+ (* 2 i))))
              (rotatef sigma0 sigma1)))))
      ;; point initialisation
      (let* ((r0 (ec-identity))
             (r1 (if (= sigma0 1) q p))
             (r2 (if (= sigma0 1) p q))
             (diff1a r1) (diff1b r2))
        (setf r2 (xadd r1 r2 pq))
        (when (ec-point-has-zero-coordinate-p r2) (return-from xdblmul nil))
        (let ((diff2a r2) (diff2b pq)
              (a-zero (fp2-zero-p (ec-curve-a curve))))
          (loop for i from (1- kbits) downto 0
                do (let* ((h (+ (aref r (* 2 i)) (aref r (1+ (* 2 i)))))
                          (t0 (if (oddp h) r1 r0))
                          (t0 (if (= 1 (ash h -1)) r2 t0))
                          (t0 (if a-zero (xdbl-e0 t0) (xdbl-a24 t0 (ec-curve-a24 curve) t)))
                          (ctl (= 1 (aref r (1+ (* 2 i)))))
                          (t1a (if ctl r1 r0))
                          (t2a (if ctl r2 r1)))
                     (when ctl (rotatef diff1a diff1b))
                     (let ((t1 (xadd t1a t2a diff1a))
                           (t2 (xadd r0 r2 diff2a)))
                       (when (oddp h) (rotatef diff2a diff2b))
                       (setf r0 t0 r1 t1 r2 t2))))
          (let ((s (if (oddp evens) r1 r0)))
            (if (= 1 (logand bitk0 bitl0)) r2 s)))))))

(defun ec-biscalar-mul-verif (sp sq kbits pq e)
  "Variable-time x([SP]P + [SQ]Q) (point.rs ec_biscalar_mul_verif); may
   normalise E's A24.  NIL on a degenerate step."
  (when (or (ec-point-has-zero-coordinate-p (ec-basis-p pq))
            (ec-point-has-zero-coordinate-p (ec-basis-q pq))
            (ec-point-has-zero-coordinate-p (ec-basis-pmq pq)))
    (return-from ec-biscalar-mul-verif nil))
  (let* ((n (max 1 (ceiling kbits 64)))
         (width (ash 1 (* 64 n)))
         (mask (1- (ash 1 kbits)))
         (s0 (logand (ldb (byte (* 64 n) 0) sp) mask))
         (s1 (logand (ldb (byte (* 64 n) 0) sq) mask)))
    (when (and (zerop s0) (zerop s1)) (return-from ec-biscalar-mul-verif nil))
    (let ((x0 (ec-basis-p pq)) (x1 (ec-basis-q pq)) (xdiff (ec-basis-pmq pq)))
      (unless (fp2-zero-p (ec-curve-a e)) (ec-curve-normalize-a24 e))
      (let ((a24 (ec-curve-a24 e)) (a24n (ec-curve-a24-normalized-p e)))
        (loop until (zerop s0)
              do (when (< s1 s0) (rotatef s0 s1) (rotatef x0 x1))
                 (let ((t0 (mod (ash s0 2) width)))
                   (cond ((< s1 t0)
                          (setf s1 (mod (- s1 s0) width))
                          (let ((xtmp x0))
                            (setf x0 (xadd x1 x0 xdiff) xdiff xtmp))
                          (when (ec-point-has-zero-coordinate-p x0) (return-from ec-biscalar-mul-verif nil)))
                         ((eq (oddp s1) (oddp s0))
                          (setf s1 (ash (mod (- s1 s0) width) -1))
                          (setf x0 (xadd x1 x0 xdiff) x1 (xdbl-a24 x1 a24 a24n))
                          (when (or (ec-point-has-zero-coordinate-p x0) (ec-point-has-zero-coordinate-p x1))
                            (return-from ec-biscalar-mul-verif nil)))
                         ((evenp s1)
                          (setf s1 (ash s1 -1))
                          (setf xdiff (xadd x1 xdiff x0) x1 (xdbl-a24 x1 a24 a24n))
                          (when (or (ec-point-has-zero-coordinate-p xdiff) (ec-point-has-zero-coordinate-p x1))
                            (return-from ec-biscalar-mul-verif nil)))
                         (t
                          (setf s0 (ash s0 -1))
                          (setf xdiff (xadd x0 xdiff x1) x0 (xdbl-a24 x0 a24 a24n))
                          (when (or (ec-point-has-zero-coordinate-p xdiff) (ec-point-has-zero-coordinate-p x0))
                            (return-from ec-biscalar-mul-verif nil))))))
        (loop while (evenp s1)
              do (setf s1 (ash s1 -1) x1 (xdbl-a24 x1 a24 a24n)))
        (unless (= s1 1) (setf x1 (ec-mul x1 s1 kbits e)))
        (unless (ec-point-has-zero-coordinate-p x1) x1)))))

(defun ec-points-to-bary-coordinates (p q pmq)
  "(values u v w) with P + Q = (u - v : w), P - Q = (u + v : w)."
  (let* ((t0 (fp2-add (ec-point-x p) (ec-point-z p)))
         (t1 (fp2-sub (ec-point-x p) (ec-point-z p)))
         (t2 (fp2-add (ec-point-x q) (ec-point-z q)))
         (t3 (fp2-sub (ec-point-x q) (ec-point-z q)))
         (t0 (fp2-mul t0 t3))
         (t1 (fp2-mul t1 t2))
         (lam (fp2-add t1 t0))
         (mu (fp2-sub t1 t0))
         (t0 (fp2-sqr (fp2-mul (ec-point-z pmq) lam)))
         (t1 (fp2-mul mu (ec-point-x pmq)))
         (t2 (fp2-mul mu (ec-point-z pmq)))
         (t3 (fp2-sqr t1))
         (w (fp2-mul t1 t2)))
    (values (fp2-add t3 t0) (fp2-sub t3 t0) (fp2-add w w))))
