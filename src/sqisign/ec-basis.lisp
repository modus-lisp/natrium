;;;; sqisign/ec-basis.lisp — deterministic 2^f-torsion bases with the public
;;;; key's hint, and full-order bases of E[p+1]: sqisign-verify's ec/basis.rs
;;;; (the non-`compact` parts) with the level-I constants of precomp/p324_3.rs.

(in-package #:natrium.sqisign)

(export '(+cofactor+ +two-adic-exponent+ +cofactor-bitlength+ +extra-torsion+
          difference-points difference-point on-curve-p
          ec-basis-e0-2f ec-curve-to-basis-2f-to-hint ec-curve-to-basis-2f-from-hint
          ec-basis-p-plus-one))

(defconstant +cofactor+ 3)
(defconstant +two-adic-exponent+ 324)
(defconstant +cofactor-bitlength+ 2)
(defconstant +extra-torsion+ 2)
(defconstant +basis-search-nqr-candidates+ 1024)
(defconstant +basis-search-qr-candidates+ 256)

(defun %hex-bytes (s)
  (let ((v (make-array (floor (length s) 2) :element-type '(unsigned-byte 8))))
    (dotimes (i (length v) v)
      (setf (aref v i) (parse-integer s :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))))

;;; x(P0), x(Q0), x(P0 - Q0): the 2^324-torsion basis of E0 (precomp/p324_3.rs)
(defparameter *e0-basis-px*
  (fp2-decode (%hex-bytes
   "d3c47bf17a9dd732f5747cb7ad4b14d1d912fe3bd8b1ef44e645c859efe1cceea90afd128cac94572f2e60ba538789697239958fd1ca9c11004738ded20fca8fa673378a2fa5e7d12db6681e962aad13521f")))
(defparameter *e0-basis-qx*
  (fp2-decode (%hex-bytes
   "5b38a6b15722517912f14b9f0108a084348a48ca72069e84b0288cefb5ed6a9648aaa7aa70f726ff17bb365b94956deecb6f922822a616d290ac5f0c03d54e02ef2ba4c8a4a49fe217bfd27f56dec60da21d")))
(defparameter *e0-basis-pmqx*
  (fp2-decode (%hex-bytes
   "e6e0cb9f4c977bed89aa1bc70c6c6b5670a9434ceaf1df808359c13cd192c5ff86e74b3d68d2775c2727a4f7bec5fb1465bbed9aad02bc78461366f48f84026aadd4f1508f94c76682d4295a0df06e9fbb08")))

(defun difference-points (p q curve)
  "(values x(P+Q)-or-x(P-Q) candidates) in the reference's order: (bxz+disc, bxz-disc)."
  (let* ((c (ec-curve-c curve)) (a (ec-curve-a curve))
         (t0 (fp2-mul (ec-point-x p) (ec-point-x q)))
         (t1 (fp2-mul (ec-point-z p) (ec-point-z q)))
         (bxx (fp2-mul (fp2-sqr (fp2-sub t0 t1)) c))
         (bxz (fp2-add t0 t1))
         (t0 (fp2-mul (ec-point-x p) (ec-point-z q)))
         (t1 (fp2-mul (ec-point-z p) (ec-point-x q)))
         (bxz (fp2-mul bxz (fp2-add t0 t1)))
         (bzz (fp2-mul (fp2-sqr (fp2-sub t0 t1)) c))
         (bxz (fp2-mul bxz c))
         (two-a-term (fp2-mul (fp2-mul t0 t1) a))
         (bxz (fp2-add bxz (fp2-add two-a-term two-a-term)))
         (scale (fp2-mul (fp2-mul (fp2-conjugate c) c) (fp2-conjugate bzz)))
         (bxx (fp2-mul bxx scale))
         (bxz (fp2-mul bxz scale))
         (bzz (fp2-mul bzz scale))
         (disc (fp2-sqrt (fp2-sub (fp2-sqr bxz) (fp2-mul bxx bzz)))))
    (values (make-ec-point (fp2-add bxz disc) bzz)
            (make-ec-point (fp2-sub bxz disc) bzz))))

(defun difference-point (p q curve)
  (nth-value 1 (difference-points p q curve)))

(defun on-curve-p (x curve)
  (fp2-square-p (fp2-mul (fp2-add-one (fp2-mul (fp2-add x (ec-curve-a curve)) x)) x)))

(defun %clear-cofactor-for-maximal-even-order (p curve f)
  (let ((res (ec-mul p +cofactor+ +cofactor-bitlength+ curve)))
    (loop repeat (- +two-adic-exponent+ f)
          do (setf res (xdbl-a24 res (ec-curve-a24 curve) (ec-curve-a24-normalized-p curve))))
    res))

(defun %find-nqr-factor (curve start)
  "(values point hint) or NIL: x = -A/z with z = 1 + b*i, b the first n-1 >= START-1
   with 1 + b^2 a non-square and -A/z on the curve."
  (let ((n start) (a-sq (fp2-sqr (ec-curve-a curve))) (tried 0))
    (loop
      (loop
        (let ((qr (fp-square-p (mod (1+ (* n n)) +p+))))
          (setf n (logand (1+ n) #xffff))
          (incf tried)
          (unless qr (return))
          (when (>= tried +basis-search-nqr-candidates+) (return-from %find-nqr-factor nil))))
      (let* ((b (mod (logand (1- n) #xffff) +p+))
             (z (make-fp2 1 b))
             (t0 (make-fp2 0 b))
             (tt (fp2-sub (fp2-mul a-sq t0) (fp2-sqr z))))
        (unless (fp2-square-p tt)
          (return-from %find-nqr-factor
            (values (make-ec-point (fp2-neg (ec-curve-a curve)) z) (if (<= n 128) (1- n) 0))))
        (when (>= tried +basis-search-nqr-candidates+) (return-from %find-nqr-factor nil))))))

(defun %pq-from-nqr (curve start)
  (multiple-value-bind (p hint) (%find-nqr-factor curve start)
    (when p
      (values p
              (make-ec-point (fp2-neg (fp2-add (fp2-mul (ec-curve-a curve) (ec-point-z p)) (ec-point-x p)))
                             (ec-point-z p))
              hint))))

(defun %find-na-x-coord (curve start)
  (let ((n start)
        (x (if (= start 1) (ec-curve-a curve) (fp2-mul-small (ec-curve-a curve) start)))
        (tried 0))
    (loop until (on-curve-p x curve)
          do (setf x (fp2-add x (ec-curve-a curve))
                   n (logand (1+ n) #xff))
             (incf tried)
             (when (>= tried +basis-search-qr-candidates+) (return-from %find-na-x-coord nil)))
    (values x (if (< n 128) n 0))))

(defun %pq-from-qr (curve start)
  (multiple-value-bind (x hint) (%find-na-x-coord curve start)
    (when x
      (values (ec-point-from-x x)
              (ec-point-from-x (fp2-neg (fp2-add (ec-curve-a curve) x)))
              hint))))

(defun ec-basis-e0-2f (curve f)
  (let ((p (ec-point-from-x *e0-basis-px*))
        (q (ec-point-from-x *e0-basis-qx*)))
    (loop repeat (- +two-adic-exponent+ f)
          do (setf p (xdbl-e0 p) q (xdbl-e0 q)))
    (make-ec-basis p q (difference-point p q curve))))

(defun ec-curve-to-basis-2f-to-hint (curve f e)
  "(values basis hint) for the deterministic 2^F-torsion basis of CURVE
   (normalised in place), or NIL."
  (ec-curve-normalize-curve-and-a24 curve)
  (when (fp2-zero-p (ec-curve-a curve))
    (return-from ec-curve-to-basis-2f-to-hint (values (ec-basis-e0-2f curve f) 0)))
  (let ((hint-a (fp2-square-p (ec-curve-a curve))))
    (multiple-value-bind (p q hint) (if hint-a (%pq-from-nqr curve 1) (%pq-from-qr curve 1))
      (unless p (return-from ec-curve-to-basis-2f-to-hint nil))
      (let* ((p (%clear-cofactor-for-maximal-even-order p curve f))
             (q (%clear-cofactor-for-maximal-even-order q curve f)))
        (multiple-value-bind (plus minus) (difference-points p q curve)
          (let ((basis-q minus))
            (when (> e 0)
              (let* ((t1 (ec-dbl-iter basis-q (- f e) curve))
                     (t2 (ec-dbl-iter plus (- f e) curve))
                     (t0 (fp2-sub (fp2-mul (ec-point-x t1) (ec-point-z t2))
                                  (fp2-mul (ec-point-x t2) (ec-point-z t1))))
                     (zz (fp2-mul (ec-point-z t1) (ec-point-z t2)))
                     (t0 (fp2-mul t0 (fp2-mul zz (fp2-sqr (fp2-conjugate zz)))))
                     (root (fp2-sqrt (fp2-sqr t0))))
                (when (fp2= t0 root) (setf basis-q plus))))
            (values (make-ec-basis p basis-q q)
                    (logior (ash hint 1) (if hint-a 1 0)))))))))

(defun ec-curve-to-basis-2f-from-hint (curve f hint)
  "The 2^F-torsion basis of CURVE (normalised in place) given the public HINT, or NIL."
  (ec-curve-normalize-curve-and-a24 curve)
  (when (fp2-zero-p (ec-curve-a curve))
    (return-from ec-curve-to-basis-2f-from-hint (ec-basis-e0-2f curve f)))
  (let ((hint-a (= 1 (logand hint 1)))
        (hint-p (ash hint -1))
        p q)
    (cond ((zerop hint-p)
           ;; the signer did not find a small index; redo the search past 128
           (multiple-value-setq (p q) (if hint-a (%pq-from-nqr curve 128) (%pq-from-qr curve 128)))
           (unless p (return-from ec-curve-to-basis-2f-from-hint nil)))
          ((not hint-a)
           (let ((x (fp2-mul-small (ec-curve-a curve) hint-p)))
             (setf p (ec-point-from-x x)
                   q (ec-point-from-x (fp2-neg (fp2-add (ec-curve-a curve) x))))))
          (t
           (let ((z (make-fp2 1 hint-p)))
             (setf p (make-ec-point (fp2-neg (ec-curve-a curve)) z)
                   q (make-ec-point (fp2-neg (fp2-add (fp2-mul (ec-curve-a curve) z) (ec-point-x p))) z)))))
    (let ((p (%clear-cofactor-for-maximal-even-order p curve f))
          (q (%clear-cofactor-for-maximal-even-order q curve f)))
      (make-ec-basis p (difference-point p q curve) q))))

(defun ec-basis-p-plus-one (curve)
  "A basis of E[p+1] (normalising CURVE in place): the first two points
   x = 1 + m*i of full order that are independent at every prime, or NIL."
  (ec-curve-normalize-curve-and-a24 curve)
  (let* ((f +two-adic-exponent+)
         (cof +cofactor+)
         (primes (let ((c cof) (d 3) (out '()))
                   (loop while (<= (* d d) c)
                         do (when (zerop (mod c d))
                              (push d out)
                              (loop while (zerop (mod c d)) do (setf c (floor c d))))
                            (incf d 2))
                   (when (> c 1) (push c out))
                   (nreverse out)))
         (n (1+ +p+))
         (nbits (+ f (integer-length cof))))
    (labels ((cofactor-multiple (pt l)
               (if (= l 2)
                   (ec-dbl-iter (ec-mul pt cof (integer-length cof) curve) (1- f) curve)
                   (ec-dbl-iter (ec-mul pt (floor cof l) (integer-length (floor cof l)) curve) f curve)))
             (independent-at-p (r pt l)
               ;; [N/l]PT must not be +-[k][N/l]R for 1 <= k <= (l-1)/2
               (let* ((rl (cofactor-multiple r l))
                      (tl (cofactor-multiple pt l))
                      (acc rl) (prev (ec-identity)))
                 (loop repeat (floor (1- l) 2)
                       do (when (ec-point= acc tl) (return-from independent-at-p nil))
                          (psetf acc (xadd acc rl prev) prev acc))
                 t))
             (full-order-p (pt)
               (and (not (ec-point-zero-p (cofactor-multiple pt 2)))
                    (every (lambda (l) (not (ec-point-zero-p (cofactor-multiple pt l)))) primes)
                    (ec-point-zero-p (ec-mul pt n nbits curve)))))
      (let ((first nil))
        (loop for m from 1 below (ash 1 16)
              for x = (make-fp2 1 m)
              do (when (on-curve-p x curve)
                   (let ((pt (ec-point-from-x x)))
                     (when (full-order-p pt)
                       (if (null first)
                           (setf first pt)
                           (unless (ec-point= (cofactor-multiple first 2) (cofactor-multiple pt 2))
                             (when (every (lambda (l) (independent-at-p first pt l)) primes)
                               (return-from ec-basis-p-plus-one
                                 (make-ec-basis first pt (difference-point first pt curve))))))))))
        nil))))
