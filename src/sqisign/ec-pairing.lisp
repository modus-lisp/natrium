;;;; SQIsign: 2^e Weil and reduced Tate pairings via cubical biextension
;;;; arithmetic, and discrete logarithms in the 2^e-torsion of Fp2^*.
;;;; Transcribed from sqisign-verify 0.6.1 src/ec/pairing.rs; scalars are
;;;; non-negative integers (the Rust code's little-endian u64 words).

(in-package #:natrium.sqisign)

(export '(weil reduced-tate clear-cofac fp2-dlog-2e ec-dlog-2-tate
          +max-dlog-bits+ make-dlog-table dlog-table-bits fp2-dlog-2e-fixed))

;;; Cubical arithmetic

(defun %cubical-add (p q ix-pq)
  (let* ((t0 (fp2-add (ec-point-x p) (ec-point-z p)))
         (t1 (fp2-sub (ec-point-x p) (ec-point-z p)))
         (t2 (fp2-add (ec-point-x q) (ec-point-z q)))
         (t3 (fp2-sub (ec-point-x q) (ec-point-z q)))
         (t0 (fp2-mul t0 t3))
         (t1 (fp2-mul t1 t2))
         (t2 (fp2-add t0 t1))
         (t3 (fp2-sub t0 t1)))
    (make-ec-point (fp2-mul ix-pq (fp2-sqr t2)) (fp2-sqr t3))))

(defun %cubical-dbladd (p q ix-pq a24)
  "(values P+Q 2Q)."
  (let* ((t0 (fp2-add (ec-point-x p) (ec-point-z p)))
         (t1 (fp2-sub (ec-point-x p) (ec-point-z p)))
         (ppq-x (fp2-add (ec-point-x q) (ec-point-z q)))
         (t3 (fp2-sub (ec-point-x q) (ec-point-z q)))
         (t2 (fp2-sqr ppq-x))
         (qq-z (fp2-sqr t3))
         (t0 (fp2-mul t0 t3))
         (t1 (fp2-mul t1 ppq-x))
         (ppq-x (fp2-add t0 t1))
         (t3 (fp2-sub t0 t1))
         (ppq-z (fp2-sqr t3))
         (ppq-x (fp2-mul ix-pq (fp2-sqr ppq-x)))
         (t3 (fp2-sub t2 qq-z))
         (qq-x (fp2-mul t2 qq-z))
         (t0 (fp2-add (fp2-mul t3 (ec-point-x a24)) qq-z))
         (qq-z (fp2-mul t0 t3)))
    (values (make-ec-point ppq-x ppq-z) (make-ec-point qq-x qq-z))))

(defun %biext-ladder-2e (e pq q ix-p a24)
  (let ((pnq pq) (nq q))
    (dotimes (i e) (multiple-value-setq (pnq nq) (%cubical-dbladd pnq nq ix-p a24)))
    (values pnq nq)))

(defun %point-ratio (pnq nq p)
  (make-ec-point (fp2-mul (ec-point-x nq) (ec-point-x p)) (ec-point-x pnq)))

(defun %translate (p tt)
  "P translated by the 2-torsion point TT."
  (let ((px (fp2-sub (fp2-mul (ec-point-x tt) (ec-point-x p)) (fp2-mul (ec-point-z tt) (ec-point-z p))))
        (pz (fp2-sub (fp2-mul (ec-point-z tt) (ec-point-x p)) (fp2-mul (ec-point-x tt) (ec-point-z p)))))
    (when (fp2-zero-p (ec-point-x tt)) (setf px (ec-point-z p) pz (ec-point-x p)))
    (when (fp2-zero-p (ec-point-z tt)) (setf px (ec-point-x p) pz (ec-point-z p)))
    (make-ec-point px pz)))

(defstruct (%pairing-params (:conc-name %pp-)) e p q pq ix-p ix-q a24)

(defun %monodromy-i (pp swap-pq)
  (multiple-value-bind (p q ix-p)
      (if swap-pq
          (values (%pp-q pp) (%pp-p pp) (%pp-ix-q pp))
          (values (%pp-p pp) (%pp-q pp) (%pp-ix-p pp)))
    (multiple-value-bind (pnq nq) (%biext-ladder-2e (1- (%pp-e pp)) (%pp-pq pp) q ix-p (%pp-a24 pp))
      (setf pnq (%translate pnq nq)
            nq (%translate nq nq))
      (%point-ratio pnq nq p))))

(defun %cubical-normalization (p q)
  (destructuring-bind (i0 i1 i2 i3)
      (fp2-batched-inv (list (ec-point-x p) (ec-point-z p) (ec-point-x q) (ec-point-z q)))
    (values (ec-point-from-x (fp2-mul (ec-point-x p) i1))
            (ec-point-from-x (fp2-mul (ec-point-x q) i3))
            (fp2-mul (ec-point-z p) i0)
            (fp2-mul (ec-point-z q) i2))))

(defun %pairing-params (e p q pq curve)
  (multiple-value-bind (np nq ix-p ix-q) (%cubical-normalization p q)
    (ec-curve-normalize-a24 curve)
    (make-%pairing-params :e e :p np :q nq :pq pq :ix-p ix-p :ix-q ix-q
                          :a24 (ec-curve-a24 curve))))

;;; Pairings

(defun weil (e p q pq curve)
  "The 2^E Weil pairing e(P, Q) given x(P-Q) = PQ (normalizes CURVE's a24)."
  (let* ((pp (%pairing-params e p q pq curve))
         (r0 (%monodromy-i pp t))
         (r1 (%monodromy-i pp nil))
         (r (fp2-inv (fp2-mul (ec-point-x r0) (ec-point-z r1)))))
    (fp2-mul (fp2-mul r (ec-point-z r0)) (ec-point-x r1))))

(defun clear-cofac (a) (fp2-pow a +cofactor+))

(defun reduced-tate (e p q pq curve)
  "The reduced 2^E Tate pairing (normalizes CURVE's a24)."
  (let* ((e-diff (- +two-adic-exponent+ e))
         (pp (%pairing-params e p q pq curve))
         (r (%monodromy-i pp t))
         (rx (fp2-mul (ec-point-z r) (fp2-conjugate (ec-point-x r))))
         (rz (fp2-mul (ec-point-x r) (fp2-conjugate (ec-point-z r))))
         (out (clear-cofac (fp2-mul (fp2-inv rx) rz))))
    (dotimes (i e-diff out) (setf out (fp2-sqr out)))))

;;; Discrete logarithms base g in mu_{2^e}

(defun %fp2-dlog-2e-rec (len pows-f pows-g stacklen)
  "The dlog as an integer, or NIL. Mutates POWS-F / POWS-G as the Rust code does."
  (cond
    ((zerop len) 0)
    ((= len 1)
     (let* ((f (svref pows-f (1- stacklen)))
            (f-one-p (fp2-one-p f))
            (f=g (fp2= f (svref pows-g (1- stacklen)))))
       (dotimes (i (1- stacklen))
         (unless f-one-p
           (setf (svref pows-f i) (fp2-mul (svref pows-f i) (svref pows-g i))))
         (setf (svref pows-g i) (fp2-sqr (svref pows-g i))))
       (when (or f-one-p f=g) (if f-one-p 0 1))))
    (t
     (let* ((right (floor len 2))
            (left (- len right))
            (f (svref pows-f (1- stacklen)))
            (g (svref pows-g (1- stacklen))))
       (dotimes (i left) (setf f (fp2-sqr f) g (fp2-sqr g)))
       (setf (svref pows-f stacklen) f (svref pows-g stacklen) g)
       (let ((dlp1 (%fp2-dlog-2e-rec right pows-f pows-g (1+ stacklen))))
         (when dlp1
           (let ((dlp2 (%fp2-dlog-2e-rec left pows-f pows-g stacklen)))
             (when dlp2 (+ (ash dlp2 right) dlp1)))))))))

(defun fp2-dlog-2e (f g-inverse e)
  "x with F = g^x in mu_{2^E}, given G-INVERSE = g^-1; NIL on failure."
  (let ((pows-f (make-array 16 :initial-element (fp2-zero)))
        (pows-g (make-array 16 :initial-element (fp2-zero))))
    (setf (svref pows-f 0) f (svref pows-g 0) g-inverse)
    (%fp2-dlog-2e-rec e pows-f pows-g 1)))

;;; ec_dlog_2_tate: the matrix of basis RS in basis PQ

(defun %compute-kappa (p q curve)
  (let* ((xx (fp2-mul (ec-point-x p) (ec-point-x q)))
         (xz (fp2-mul (ec-point-x p) (ec-point-z q)))
         (zx (fp2-mul (ec-point-z p) (ec-point-x q)))
         (zz (fp2-mul (ec-point-z p) (ec-point-z q)))
         (k00 (fp2-sqr (fp2-sub xx zz)))
         (k11 (fp2-sqr (fp2-sub xz zx)))
         (k01 (fp2-mul (fp2-mul xx zz) (ec-curve-a curve)))
         (k01 (fp2-add k01 k01))
         (cross (fp2-mul (fp2-mul (fp2-add xx zz) (fp2-add xz zx)) (ec-curve-c curve)))
         (k01 (fp2-add k01 cross)))
    (values k00 (fp2-add k01 k01) k11)))

(defun %shared-difference-point (p1 p2 p1q p2q curve)
  (multiple-value-bind (k00 k01 k11) (%compute-kappa p1 p2 curve)
    (multiple-value-bind (k00b k01b k11b) (%compute-kappa p1q p2q curve)
      (make-ec-point (fp2-sub (fp2-mul k01b k00) (fp2-mul k01 k00b))
                     (fp2-mul (fp2-sub (fp2-mul k11b k00) (fp2-mul k11 k00b)) (ec-curve-c curve))))))

(defun %tate-dlog-partial (e p q pmq r s pm-r pm-s rm-q sm-q ix-p ix-q a24)
  (let ((e-diff (- +two-adic-exponent+ e))
        (np p) (nr r) (ns s) (npq pmq) (pnr pm-r) (pns pm-s) (nrq rm-q) (nsq sm-q))
    (dotimes (i (1- +two-adic-exponent+))
      (multiple-value-setq (npq np) (%cubical-dbladd npq np ix-q a24)))
    (dotimes (i (1- e))
      (setf pnr (%cubical-add pnr nr ix-p))
      (multiple-value-setq (nrq nr) (%cubical-dbladd nrq nr ix-q a24))
      (setf pns (%cubical-add pns ns ix-p))
      (multiple-value-setq (nsq ns) (%cubical-dbladd nsq ns ix-q a24)))
    (setf npq (%translate npq np) pnr (%translate pnr nr) nrq (%translate nrq nr)
          pns (%translate pns ns) nsq (%translate nsq ns))
    (setf np (%translate np np) nr (%translate nr nr) ns (%translate ns ns))
    (let ((w1 (make-array 5)) (w2 (make-array 5)))
      (flet ((put (i pt invert)
               (if invert
                   (setf (svref w2 i) (ec-point-x pt) (svref w1 i) (ec-point-z pt))
                   (setf (svref w1 i) (ec-point-x pt) (svref w2 i) (ec-point-z pt)))))
        (put 0 (%point-ratio npq np q) nil)
        (put 1 (%point-ratio pnr nr p) nil)
        (put 2 (%point-ratio nrq nr q) t)
        (put 3 (%point-ratio pns ns p) nil)
        (put 4 (%point-ratio nsq ns q) t))
      (dotimes (i 5)
        (let ((tmp (svref w1 i)))
          (setf (svref w1 i) (fp2-mul (svref w2 i) (fp2-conjugate (svref w1 i)))
                (svref w2 i) (fp2-mul tmp (fp2-conjugate (svref w2 i))))))
      (let ((inv (fp2-batched-inv (coerce w2 'list))))
        (dotimes (i 5)
          (let ((w (clear-cofac (fp2-mul (svref w1 i) (nth i inv)))))
            (dotimes (j e-diff) (setf w (fp2-sqr w)))
            (setf (svref w1 i) w))))
      (let* ((g (svref w1 0))
             (r2 (fp2-dlog-2e (svref w1 1) g e))
             (r1 (and r2 (fp2-dlog-2e (svref w1 2) g e)))
             (s2 (and r1 (fp2-dlog-2e (svref w1 3) g e)))
             (s1 (and s2 (fp2-dlog-2e (svref w1 4) g e))))
        (and s1 (list r1 r2 s1 s2))))))

(defun ec-dlog-2-tate (pq rs curve e)
  "Scalars (r1 r2 s1 s2) with R = [r1]P + [r2]Q, S = [s1]P + [s2]Q for 2^E-torsion
bases PQ and RS, or NIL. Like the Rust code, rescales CURVE to C = 1 in place."
  (ec-curve-normalize-a24 curve)
  (let* ((a24 (ec-curve-a24 curve))
         (p (ec-basis-p pq)) (q (ec-basis-q pq)) (pmq (ec-basis-pmq pq))
         (r (ec-basis-p rs)) (s (ec-basis-q rs)) (rms (ec-basis-pmq rs))
         pm-r pm-s rm-q sm-q)
    ;; compute_shared_difference_points
    (multiple-value-bind (k00 k01 k11) (%compute-kappa p r curve)
      (let* ((four-k (fp2-mul k00 k11))
             (four-k (fp2-add four-k four-k))
             (four-k (fp2-add four-k four-k))
             (disc (fp2-sqrt (fp2-sub (fp2-sqr k01) four-k))))
        (setf pm-r (make-ec-point (fp2-add k01 disc) (fp2-add k11 k11)))
        (setf rm-q (%shared-difference-point r q pm-r pmq curve))
        (setf pm-s (%shared-difference-point p s pm-r rms curve))
        (setf sm-q (%shared-difference-point s q pm-s pmq curve))))
    ;; cubical_normalization_dlog
    (destructuring-bind (ic ipx iqx ipz iqz irz isz ipmqz ipmrz ipmsz irmqz ismqz)
        (fp2-batched-inv (list (ec-curve-c curve) (ec-point-x p) (ec-point-x q)
                               (ec-point-z p) (ec-point-z q) (ec-point-z r) (ec-point-z s)
                               (ec-point-z pmq) (ec-point-z pm-r) (ec-point-z pm-s)
                               (ec-point-z rm-q) (ec-point-z sm-q)))
      (setf (ec-curve-a curve) (fp2-mul (ec-curve-a curve) ic)
            (ec-curve-c curve) (fp2-one))
      (let ((ix-p (fp2-mul (ec-point-z p) ipx))
            (ix-q (fp2-mul (ec-point-z q) iqx)))
        (flet ((norm (pt inv) (ec-point-from-x (fp2-mul (ec-point-x pt) inv))))
          (%tate-dlog-partial e (norm p ipz) (norm q iqz) (norm pmq ipmqz)
                              (norm r irz) (norm s isz)
                              (norm pm-r ipmrz) (norm pm-s ipmsz)
                              (norm rm-q irmqz) (norm sm-q ismqz)
                              ix-p ix-q a24))))))

;;; Fixed-base dlog table

(defconstant +max-dlog-bits+ 324)

(defstruct (dlog-table (:constructor %make-dlog-table (pows roots bits))) pows roots bits)

(defun make-dlog-table (g tt)
  "A table for dlogs base G (of order exactly 2^TT), or NIL."
  (when (<= 4 tt +max-dlog-bits+)
    (let ((pows (make-array +max-dlog-bits+ :initial-element (fp2-zero)))
          (roots (make-array 16)))
      (setf (svref pows 0) (fp2-inv g))
      (loop for k from 1 below tt do (setf (svref pows k) (fp2-sqr (svref pows (1- k)))))
      (when (fp2= (svref pows (1- tt)) (fp2-neg (fp2-one)))
        (let ((zeta-inv (svref pows (- tt 4))))
          (setf (svref roots 0) (fp2-one))
          (loop for j from 1 below 16
                do (setf (svref roots j) (fp2-mul (svref roots (1- j)) zeta-inv)))
          (%make-dlog-table pows roots tt))))))

(defun %dlog-leaf (table f len)
  (let ((shift (- 4 len)))
    (loop for x below (ash 1 len)
          when (fp2= f (svref (dlog-table-roots table)
                              (logand (- 16 (logand (ash x shift) 15)) 15)))
            return x)))

(defun %dlog-rec (table f k len)
  (if (<= len 4)
      (%dlog-leaf table f len)
      (let* ((right (floor len 2))
             (left (- len right))
             (fa f))
        (dotimes (i left) (setf fa (fp2-sqr fa)))
        (let ((lo (%dlog-rec table fa (+ k left) right)))
          (when lo
            (let ((fb f))
              (dotimes (b right)
                (when (logbitp b lo)
                  (setf fb (fp2-mul fb (svref (dlog-table-pows table) (+ k b))))))
              (let ((hi (%dlog-rec table fb (+ k right) left)))
                (when hi (+ lo (ash hi right))))))))))

(defun fp2-dlog-2e-fixed (f table)
  "x with F = g^x for TABLE's base g, or NIL."
  (%dlog-rec table f 0 (dlog-table-bits table)))
