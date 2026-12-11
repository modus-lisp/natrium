;;;; test/sqisign-test.lisp — natrium/sqisign layer by layer, against vectors that
;;;; test/sqisign-oracle writes from the reference Rust crates (sqisign-rs /
;;;; sqisign-verify 0.6.1).  Regenerate with test/sqisign-vectors/regenerate.sh.
;;;; Part of natrium/test; RUN signals an error on any failure.

(defpackage #:natrium.sqisign-test (:use #:cl #:natrium.sqisign) (:export #:run))
(in-package #:natrium.sqisign-test)

(defvar *fail* 0) (defvar *pass* 0)
(defun hex (v) (format nil "~(~{~2,'0x~}~)" (coerce v 'list)))
(defun unhex (s)
  (let ((v (make-array (floor (length s) 2) :element-type '(unsigned-byte 8))))
    (dotimes (i (length v) v) (setf (aref v i) (parse-integer s :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))))
(defun check (name got want)
  (if (equal got want) (incf *pass*)
      (progn (incf *fail*) (format t "~&FAIL ~a~%  got  ~a~%  want ~a~%" name got want))))

(defun split (s)
  (loop with start = 0 for pos = (position #\Space s :start start)
        collect (subseq s start pos) while pos do (setf start (1+ pos))))

(defparameter *vector-dir*
  (merge-pathnames "sqisign-vectors/" (asdf:system-relative-pathname "natrium" "test/")))

(defun each-case (file op fn)
  (with-open-file (in (merge-pathnames file *vector-dir*))
    (loop for line = (read-line in nil) while line
          for fields = (split line)
          when (string= (first fields) op) do (funcall fn (rest fields)))))

(defun fp-of (h) (fp-decode (unhex h)))
(defun fh (x) (hex (fp-encode x)))
(defun f2-of (h) (fp2-decode (unhex h)))
(defun f2h (x) (hex (fp2-encode x)))
(defun flag (b) (if b "01" "00"))

(defun test-fp ()
  (each-case "fp.txt" "fp"
    (lambda (f)
      (destructuring-bind (a b add sub neg mul sqr inv sqrt sq half div3 e34 raw red) f
        (let ((x (fp-of a)) (y (fp-of b)))
          (check "fp add" (fh (fp-add x y)) add)
          (check "fp sub" (fh (fp-sub x y)) sub)
          (check "fp neg" (fh (fp-neg x)) neg)
          (check "fp mul" (fh (fp-mul x y)) mul)
          (check "fp sqr" (fh (fp-sqr x)) sqr)
          (check "fp inv" (fh (fp-inv x)) inv)
          (check "fp sqrt" (fh (fp-sqrt (fp-sqr x))) sqrt)
          (check "fp is-square" (flag (fp-square-p x)) sq)
          (check "fp half" (fh (fp-half x)) half)
          (check "fp div3" (fh (fp-div3 x)) div3)
          (check "fp exp3div4" (fh (fp-exp3div4 x)) e34)
          (check "fp decode-reduce" (fh (fp-decode-reduce (unhex raw))) red)
          (check "fp encode/decode" (fh x) a)))))
  (each-case "fp.txt" "fp-small"
    (lambda (f)
      (destructuring-bind (a v r) f
        (check "fp mul-small" (fh (fp-mul-small (fp-of a) (parse-integer v :radix 16))) r))))
  (check "fp decode rejects p" (fp-decode (fp-encode +p+)) nil)
  (check "fp decode rejects 40 bytes" (fp-decode (make-array 40 :element-type '(unsigned-byte 8))) nil))

(defun test-fp2 ()
  (each-case "fp2.txt" "fp2"
    (lambda (f)
      (destructuring-bind (a b add sub mul sqr inv sq sqrt-sq sqrt-a canon lt by-i by-minus-i half) f
        (let ((x (f2-of a)) (y (f2-of b)))
          (check "fp2 add" (f2h (fp2-add x y)) add)
          (check "fp2 sub" (f2h (fp2-sub x y)) sub)
          (check "fp2 mul" (f2h (fp2-mul x y)) mul)
          (check "fp2 sqr" (f2h (fp2-sqr x)) sqr)
          (check "fp2 inv" (f2h (fp2-inv x)) inv)
          (check "fp2 is-square" (flag (fp2-square-p x)) sq)
          (check "fp2 sqrt of square" (f2h (fp2-sqrt (fp2-sqr x))) sqrt-sq)
          (check "fp2 sqrt (any input)" (f2h (fp2-sqrt x)) sqrt-a)
          (check "fp2 sqrt canonical-even" (f2h (fp2-sqrt-canonical-even (fp2-sqr x))) canon)
          (check "fp2 less-than" (flag (fp2< x y)) lt)
          (check "fp2 mul-by-i" (f2h (fp2-mul-by-i x t)) by-i)
          (check "fp2 mul-by-minus-i" (f2h (fp2-mul-by-i x nil)) by-minus-i)
          (check "fp2 half" (f2h (fp2-half x)) half)))))
  (let* ((xs (loop for k from 2 to 9 collect (make-fp2 k (* 3 k))))
         (invs (fp2-batched-inv xs)))
    (check "fp2 batched-inv" (mapcar #'f2h invs) (mapcar (lambda (x) (f2h (fp2-inv x))) xs))))

(defun pt-of (h) (make-ec-point (f2-of (subseq h 0 164)) (f2-of (subseq h 164))))
(defun ph (p) (concatenate 'string (f2h (ec-point-x p)) (f2h (ec-point-z p))))
(defun opt-ph (p) (if p (ph p) "none"))
(defun curve-of (a c flag)
  (let ((e (make-ec-curve :a (f2-of a) :c (f2-of c))))
    (when (string= flag "01") (ec-curve-normalize-a24 e))
    e))

(defun test-ec ()
  (each-case "ec.txt" "ec"
    (lambda (f)
      (destructuring-bind (a c flag p q pq j dbl0 dbl add d s kbits k m n it bary w) f
        (let ((e (curve-of a c flag)) (p* (pt-of p)) (q* (pt-of q)) (pq* (pt-of pq)))
          (check "ec j-inv" (f2h (ec-curve-j-inv e)) j)
          (check "ec xdbl-e0" (ph (xdbl-e0 p*)) dbl0)
          (check "ec dbl" (ph (ec-dbl p* e)) dbl)
          (check "ec xadd" (ph (xadd p* q* pq*)) add)
          (multiple-value-bind (d* s*) (xdbladd p* q* pq* (ec-curve-ac-to-a24 e) (ec-curve-a24-normalized-p e))
            (check "ec xdbladd dbl" (ph d*) d)
            (check "ec xdbladd add" (ph s*) s))
          (check "ec mul" (ph (ec-mul p* (parse-integer k :radix 16) (parse-integer kbits :radix 16) (copy-ec-curve e))) m)
          (check "ec dbl-iter" (ph (ec-dbl-iter p* (parse-integer n :radix 16) (copy-ec-curve e))) it)
          (multiple-value-bind (u v w*) (ec-points-to-bary-coordinates p* q* pq*)
            (check "ec bary uv" (concatenate 'string (f2h u) (f2h v)) bary)
            (check "ec bary w" (f2h w*) w))))))
  (each-case "ec.txt" "ec-tors"
    (lambda (f)
      (destructuring-bind (a c flag p flags) f
        (let ((e (curve-of a c flag)) (p* (pt-of p)))
          (check "ec two/four torsion"
                 (format nil "~:[0~;1~]~:[0~;1~]" (ec-point-two-torsion-p p* e) (ec-point-four-torsion-p p* e))
                 flags)))))
  (each-case "ec.txt" "ec-bi"
    (lambda (f)
      (destructuring-bind (a c flag p q pq kb s1 s2 r1 r2 nw mw r3) f
        (let* ((e (curve-of a c flag))
               (b (make-ec-basis (pt-of p) (pt-of q) (pt-of pq)))
               (kb (parse-integer kb :radix 16))
               (s1 (parse-integer s1 :radix 16)) (s2 (parse-integer s2 :radix 16)))
          (check "ec biscalar-mul" (opt-ph (ec-biscalar-mul s1 s2 kb b e)) r1)
          (check "ec biscalar-mul-verif" (opt-ph (ec-biscalar-mul-verif s1 s2 kb b (copy-ec-curve e))) r2)
          (let ((el (copy-ec-curve e)))
            (ec-curve-normalize-a24 el)
            (check "ec ladder3pt"
                   (opt-ph (ec-ladder3pt (parse-integer mw :radix 16) (parse-integer nw :radix 16)
                                         (ec-basis-p b) (ec-basis-q b) (ec-basis-pmq b) el))
                   r3)))))))

(defun ch (e) (concatenate 'string (f2h (ec-curve-a e)) (f2h (ec-curve-c e))))
(defun curve-hex (h) (make-ec-curve :a (f2-of (subseq h 0 164)) :c (f2-of (subseq h 164))))
(defun bh (b) (concatenate 'string (ph (ec-basis-p b)) (ph (ec-basis-q b)) (ph (ec-basis-pmq b))))
(defun hex-int (h) (parse-integer h :radix 16))

(defun test-ec-isogeny-and-basis ()
  (each-case "ecb.txt" "ecb-iso"
    (lambda (f)
      (destructuring-bind (k n ker cod &optional h0) f
        (let* ((n (hex-int n)) (e0 (ec-curve-init)))
          (multiple-value-bind (b0 hint0) (ec-curve-to-basis-2f-to-hint e0 n 0)
            (check "ecb e0 hint" (format nil "~(~2,'0x~)" hint0) (or h0 "00"))
            (let ((ker* (ec-ladder3pt (hex-int k) 6 (ec-basis-p b0) (ec-basis-q b0) (ec-basis-pmq b0) e0)))
              (check "ecb kernel" (ph ker*) ker)
              (let ((c (iso-isogeny-2chain-from e0 ker* n)))
                (check "ecb 2-chain codomain" (if c (ch c) "none") cod))))))))
  (each-case "ecb.txt" "ecb-hint"
    (lambda (f)
      (destructuring-bind (cod fh eh b &optional hint fb) f
        (let ((c (curve-hex cod)) (ff (hex-int fh)) (ee (hex-int eh)))
          (multiple-value-bind (basis h) (ec-curve-to-basis-2f-to-hint c ff ee)
            (check "ecb to-hint basis" (if basis (bh basis) "none") b)
            (when basis
              (check "ecb hint" (format nil "~(~2,'0x~)" h) hint)
              (let ((fb* (ec-curve-to-basis-2f-from-hint (curve-hex cod) ff (hex-int hint))))
                (check "ecb from-hint basis" (if fb* (bh fb*) "none") fb))))))))
  (each-case "ecb.txt" "ecb-theta"
    (lambda (f)
      (destructuring-bind (th cod &optional m) f
        (multiple-value-bind (c mm) (ec-theta-to-montgomery (pt-of th))
          (check "ecb theta->montgomery curve" (if c (ch c) "none") cod)
          (when c
            (check "ecb theta->montgomery matrix"
                   (format nil "~{~a~}" (mapcar #'f2h (list (ec-change-coord-a mm) (ec-change-coord-b mm)
                                                            (ec-change-coord-c mm) (ec-change-coord-d mm))))
                   m))))))
  (each-case "ecb.txt" "ecb-diff"
    (lambda (f)
      (destructuring-bind (p q dp dm) f
        (multiple-value-bind (a b) (difference-points (pt-of p) (pt-of q) (ec-curve-init))
          (check "ecb difference-points" (list (ph a) (ph b)) (list dp dm))))))
  (each-case "ecb.txt" "ecb-pp1"
    (lambda (f)
      (destructuring-bind (cod b) f
        (let ((r (ec-basis-p-plus-one (curve-hex cod))))
          (check "ecb basis of E[p+1]" (if r (bh r) "none") b))))))

(defun basis-of (h) (make-ec-basis (pt-of (subseq h 0 328)) (pt-of (subseq h 328 656)) (pt-of (subseq h 656))))
(defun wh (n) (format nil "~(~96,'0x~)" n))

(defun test-pairing ()
  (each-case "pair.txt" "pair-w"
    (lambda (f)
      (destructuring-bind (eh cod b w tt) f
        (let ((e (hex-int eh)) (bb (basis-of b)))
          (check "weil" (f2h (weil e (ec-basis-p bb) (ec-basis-q bb) (ec-basis-pmq bb) (curve-hex cod))) w)
          (check "reduced tate" (f2h (reduced-tate e (ec-basis-p bb) (ec-basis-q bb) (ec-basis-pmq bb) (curve-hex cod))) tt)))))
  ;; pair-dl lines are each followed by pair-dlc: the curve as ec_dlog_2_tate leaves it
  (let ((pending nil))
    (each-case "pair.txt" "pair-dl"
      (lambda (f)
        (destructuring-bind (eh cod pq rs sa sb sc sd &rest out) f
          (declare (ignore sa sb sc sd))
          (let* ((c (curve-hex cod))
                 (r (ec-dlog-2-tate (basis-of pq) (basis-of rs) c (hex-int eh))))
            (check "ec-dlog-2-tate" (if r (mapcar #'wh r) '("none")) out)
            (push (ch c) pending)))))
    (setf pending (nreverse pending))
    (each-case "pair.txt" "pair-dlc"
      (lambda (f) (check "ec-dlog-2-tate curve" (pop pending) (first f)))))
  (each-case "pair.txt" "pair-d2e"
    (lambda (f)
      (destructuring-bind (eh fh gh want &optional x) f
        (declare (ignore x))
        (let ((r (fp2-dlog-2e (f2-of fh) (f2-of gh) (hex-int eh))))
          (check "fp2-dlog-2e" (if r (wh r) "none") want)))))
  (each-case "pair.txt" "pair-tab"
    (lambda (f)
      (destructuring-bind (eh gh fh want) f
        (let ((tab (make-dlog-table (f2-of gh) (hex-int eh))))
          (if (string= want "notable")
              (check "dlog table rejected" (not tab) t)
              (let ((r (and tab (fp2-dlog-2e-fixed (f2-of fh) tab))))
                (check "fp2-dlog-2e-fixed" (if r (wh r) "none") want))))))))

(defun cpt-of (h) (make-couple-point (pt-of (subseq h 0 328)) (pt-of (subseq h 328))))
(defun cph (c) (concatenate 'string (ph (couple-point-p1 c)) (ph (couple-point-p2 c))))

(defun test-theta ()
  (each-case "theta.txt" "theta"
    (lambda (f)
      (destructuring-bind (nh mode curves ker pts &rest out) f
        (let* ((e12 (make-couple-curve (curve-hex (subseq curves 0 328)) (curve-hex (subseq curves 328))))
               (k (make-theta-kernel (cpt-of (subseq ker 0 656)) (cpt-of (subseq ker 656))))
               (points (if (string= pts "-") '() (mapcar #'cpt-of (split-on #\, pts))))
               (mode (intern (string-upcase mode) :keyword))
               (a24 (car (last out)))
               (want (butlast out)))
          (multiple-value-bind (cod imgs) (theta-chain-compute-and-eval (hex-int nh) e12 k points mode)
            (check (format nil "theta chain ~(~a~)" mode)
                   (if cod
                       (list (concatenate 'string (ch (couple-curve-e1 cod)) (ch (couple-curve-e2 cod)))
                             (if imgs (format nil "~{~a~^,~}" (mapcar #'cph imgs)) "-"))
                       (list "none"))
                   want)
            (check "theta chain a24 caches"
                   (concatenate 'string (ph (ec-curve-a24 (couple-curve-e1 e12))) (ph (ec-curve-a24 (couple-curve-e2 e12))))
                   a24)))))))

(defun split-on (ch s)
  (loop with start = 0 for pos = (position ch s :start start)
        collect (subseq s start pos) while pos do (setf start (1+ pos))))

(defun test-verify ()
  (each-case "verify.txt" "vfy-cmp"
    (lambda (f)
      (destructuring-bind (sig csig) f
        (let ((c (compress-signature (signature-from-bytes (unhex sig)))))
          (check "compress" (and c (hex (compressed-to-bytes c))) csig)
          (check "compressed round trip" (hex (compressed-to-bytes (compressed-from-bytes (unhex csig)))) csig)
          (check "signature round trip" (hex (signature-to-bytes (signature-from-bytes (unhex sig)))) sig)))))
  (each-case "verify.txt" "vfy-dec"
    (lambda (f)
      (destructuring-bind (pk csig want) f
        (let ((s (decompress-signature (public-key-from-bytes (unhex pk)) (compressed-from-bytes (unhex csig)))))
          (check "decompress" (if s (hex (signature-to-bytes s)) "none") want)
          (check "public key round trip" (hex (public-key-to-bytes (public-key-from-bytes (unhex pk)))) pk)))))
  (each-case "verify.txt" "vfy"
    (lambda (f)
      (destructuring-bind (pkh msgh sigh want) f
        (let* ((pk (public-key-from-bytes (unhex pkh)))
               (msg (if (string= msgh "-") (unhex "") (unhex msgh)))
               (sb (unhex sigh))
               (got (cond ((null pk) "nopk")
                          ((= (length sb) +signature-bytes+)
                           (let ((s (signature-from-bytes sb)))
                             (cond ((null s) "nodecode") ((sqisign-verify pk s msg) "01") (t "00"))))
                          (t (let ((s (compressed-from-bytes sb)))
                               (cond ((null s) "nodecode") ((sqisign-verify-compressed pk s msg) "01") (t "00")))))))
          (check (format nil "verify ~d-byte" (length sb)) got want))))))

;;; --- mp: the fixed-precision Ibz of the signing side, and the RNG streams ------------

(defun z-of (s)
  "BOUND:HEX (the active limbs, big-endian two's complement) as an IBZ."
  (let ((c (position #\: s)))
    (make-ibz (parse-integer s :start (1+ c) :radix 16) (parse-integer s :end c :radix 16))))
(defun zh (x)
  (let ((n (ceiling (ibz-bitlen x) 64)))
    (format nil "~(~x~):~(~v,'0x~)" (ibz-bitlen x) (* 16 n) (ldb (byte (* 64 n) 0) (ibz-value x)))))
(defun oz (x) (if x (zh x) "none"))
(defun fl (b) (if b "1" "0"))
(defun dec (s) (parse-integer s))
(defun ds (n) (format nil "~d" n))
(defun bytes-of (s) (if (string= s "-") (unhex "") (unhex s)))
(defun ascii (s) (map '(vector (unsigned-byte 8)) #'char-code s))
(defun split-of (seedhex)
  (let ((seed (unhex seedhex)))
    (make-split-rng (make-shake-rng seed (ascii "key")) (make-shake-rng seed (ascii "def")))))
(defun after (r) (format nil "~a ~a" (hex (rng-fill r 16)) (hex (rng-fill-default r 16))))

(defun test-rng ()
  (each-case "rng.txt" "rng-shake"
    (lambda (f)
      (let ((r (make-shake-rng (unhex (first f)) (unhex (second f)))))
        (dolist (field (cddr f))
          (let* ((c (position #\: field)) (n (dec (subseq field 0 c))))
            (check "shake-rng fill" (if (zerop n) "-" (hex (rng-fill r n))) (subseq field (1+ c))))))))
  (each-case "rng.txt" "rng-split"
    (lambda (f)
      (destructuring-bind (seed a b c d e g af1 af2) f
        (let ((sp (split-of seed)))
          (check "split fill" (hex (rng-fill sp 7)) a)
          (check "split fill-default" (hex (rng-fill-default sp 9)) b)
          (check "default-domain fill" (hex (rng-fill (make-default-domain sp) 5)) c)
          (check "default-domain fill-default" (hex (rng-fill-default (make-default-domain sp) 11)) d)
          (check "nested default-domain" (hex (rng-fill (make-default-domain (make-default-domain sp)) 13)) e)
          (check "default-domain over shake" (hex (rng-fill (make-default-domain (make-shake-rng (unhex seed) (ascii "key"))) 6)) g)
          (check "split after" (after sp) (format nil "~a ~a" af1 af2))))))
  ;; the stream in pieces is the one-shot SHAKE256 output
  (let* ((msg (ascii "natrium sha3-squeeze")) (whole (natrium:shake256 msg 700))
         (st (natrium:sha3-update (natrium:make-shake256-state) msg))
         (parts (loop for n in '(0 1 135 136 2 300 126) collect (natrium:sha3-squeeze st n))))
    (check "sha3-squeeze pieces" (hex (apply #'concatenate '(vector (unsigned-byte 8)) parts)) (hex whole))))

(defun test-mp-ct ()
  (each-case "mpct.txt" "mp-ct"
    (lambda (f)
      (destructuring-bind (x y a b i j u v s m32 m64 c &rest want) f
        (let* ((x (dec x)) (y (dec y)) (a (dec a)) (b (dec b)) (i (dec i)) (j (dec j))
               (u (dec u)) (v (dec v)) (s (dec s)) (m32 (dec m32)) (m64 (dec m64)) (c (string= c "1"))
               (d (dec (nth 29 want)))
               (got (append
                     (list (ct-is-nonzero x) (ct-is-zero x) (ct-is-lessthan x y) (ct-limb-bit-length x) (ct-mask x)
                           (ct-mask-bool c) (ct-abs64 a) (ct-shr-sat64 x s) (ct-max0 i) (ct-negate-mask-i32 m32 i))
                     (multiple-value-list (ct-swap-u64 m64 x y))
                     (multiple-value-list (ct-swap-i32 m32 i j))
                     (multiple-value-list (ct-swap-i64 m64 a b))
                     (list (ct-select32 c i j) (ct-select-u32 c u v) (ct-select-u64 c x y)
                           (ct-max i j) (ct-min i j) (ct-max-u32 u v) (ct-min-u32 u v) (ct-max-u64 x y))
                     (multiple-value-list (ct-abs-sign-i64 a))
                     (list (ct-isqrt-32 u) (ct-mul-high a b) (ct-sqr-high a) d (ct-div-unsigned-nonzero x d)
                           (ct-div-unsigned-nonzero x (logior y 1)) (ct-barrier x) (ct-barrier-u32 u) (ct-barrier-i32 i)))))
          (loop for g in got for w in want for k from 0
                do (check (format nil "mp ct helper ~d" k) (ds g) w)))))))

(defun test-mp ()
  (each-case "mp.txt" "mp-bin"
    (lambda (f)
      (destructuring-bind (a b add sub mul cmp lt q r md dv gcd rb addsb) f
        (let ((x (z-of a)) (y (z-of b)))
          (check "ibz roundtrip" (zh x) a)
          (check "ibz-add" (zh (ibz-add x y)) add)
          (check "ibz-sub" (zh (ibz-sub x y)) sub)
          (check "ibz-mul" (zh (ibz-mul x y)) mul)
          (check "ibz-cmp" (ds (ibz-cmp x y)) cmp)
          (check "ibz-ct-lt-mask" (ds (ibz-ct-lt-mask x y)) lt)
          (unless (string= q "-")
            (multiple-value-bind (qq rr) (ibz-div x y)
              (check "ibz-div q" (zh qq) q)
              (check "ibz-div r" (zh rr) r))
            (check "ibz-modulo" (zh (ibz-modulo x y)) md)
            (check "ibz-divides" (fl (ibz-divides x y)) dv))
          (check "ibz-gcd" (zh (ibz-gcd x y)) gcd)
          (check "ibz-add-and-set-bound" (zh (ibz-add-and-set-bound x y (parse-integer rb :radix 16))) addsb)))))
  (each-case "mp.txt" "mp-div"
    (lambda (f)
      (destructuring-bind (n d q r md dv) f
        (let ((x (z-of n)) (y (z-of d)))
          (multiple-value-bind (qq rr) (ibz-div x y)
            (check "ibz-div long q" (zh qq) q)
            (check "ibz-div long r" (zh rr) r))
          (check "ibz-modulo long" (zh (ibz-modulo x y)) md)
          (check "ibz-divides long" (fl (ibz-divides x y)) dv)))))
  (each-case "mp.txt" "mp-xgcd"
    (lambda (f)
      (destructuring-bind (a b g u v) f
        (multiple-value-bind (gg uu vv) (ibz-xgcd (z-of a) (z-of b))
          (check "ibz-xgcd g" (zh gg) g)
          (check "ibz-xgcd u" (zh uu) u)
          (check "ibz-xgcd v" (zh vv) v)))))
  (each-case "mp.txt" "mp-inv"
    (lambda (f)
      (destructuring-bind (a m r) f
        (check "ibz-invmod" (oz (ibz-invmod (z-of a) (z-of m))) r))))
  (each-case "mp.txt" "mp-invh"
    (lambda (f)
      (destructuring-bind (x e m a r) f
        (let ((hm (ibz-mod2exp (z-of x) (parse-integer e :radix 16))))
          (check "ibz-mod2exp (hidden limbs)" (zh hm) m)
          (check "ibz-invmod over hidden limbs" (oz (ibz-invmod (z-of a) hm)) r)))))
  (each-case "mp.txt" "mp-crt"
    (lambda (f)
      (destructuring-bind (a1 a2 m1 m2 r) f
        (check "ibz-crt" (zh (ibz-crt (z-of a1) (z-of a2) (z-of m1) (z-of m2))) r))))
  (each-case "mp.txt" "mp-un"
    (lambda (f)
      (destructuring-bind (a neg abs bs bsct two pos zero one even odd get nz base sib cm cneg) f
        (let ((x (z-of a)))
          (check "ibz-neg" (zh (ibz-neg x)) neg)
          (check "ibz-abs" (zh (ibz-abs x)) abs)
          (check "ibz-bitsize" (ds (ibz-bitsize x)) bs)
          (check "ibz-bitsize-ct" (ds (ibz-bitsize-ct x)) bsct)
          (check "ibz-two-adic" (ds (ibz-two-adic x)) two)
          (check "ibz predicates" (list (fl (ibz-positive-p x)) (fl (ibz-zero-p x)) (fl (ibz-one-p x)) (fl (ibz-even-p x)) (fl (ibz-odd-p x)))
                 (list pos zero one even odd))
          (check "ibz-get" (ds (ibz-get x)) get)
          (check "ibz-ct-nonzero-mask" (ds (ibz-ct-nonzero-mask x)) nz)
          (check "ibz-size-in-base" (ds (ibz-size-in-base x (dec base))) sib)
          (check "ibz-cneg" (zh (ibz-cneg x (dec cm))) cneg)))))
  (each-case "mp.txt" "mp-sh"
    (lambda (f)
      (destructuring-bind (a e1 e2 e3 d m md) f
        (let ((x (z-of a)))
          (check "ibz-div-2exp" (zh (ibz-div-2exp x (parse-integer e1 :radix 16))) d)
          (check "ibz-mul-2exp" (zh (ibz-mul-2exp x (parse-integer e2 :radix 16))) m)
          (check "ibz-mod2exp" (zh (ibz-mod2exp x (parse-integer e3 :radix 16))) md)))))
  (each-case "mp.txt" "mp-bound"
    (lambda (f)
      (destructuring-bind (a nb s1 s2 w1 w2) f
        (let ((x (z-of a)) (b (parse-integer nb :radix 16)))
          (check "ibz-set-bound" (zh (ibz-set-bound (z-of a) b)) s1)
          (check "ibz-set-bound-ct" (zh (ibz-set-bound-ct (z-of a) b)) s2)
          (check "ibz-with-bound" (zh (ibz-with-bound x b)) w1)
          (check "ibz-with-bound-ct" (zh (ibz-with-bound-ct x b)) w2)
          (check "ibz-with-bound leaves its argument" (zh x) a)))))
  (each-case "mp.txt" "mp-ext"
    (lambda (f)
      (destructuring-bind (a off u i) f
        (let ((x (z-of a)) (o (dec off)))
          (check "ibz-extract-u64" (ds (ibz-extract-u64 x o)) u)
          (check "ibz-extract-i64" (ds (ibz-extract-i64 x o)) i)))))
  (each-case "mp.txt" "mp-int"
    (lambda (f)
      (destructuring-bind (a k rb m s) f
        (let ((x (z-of a)) (k (dec k)) (rb (parse-integer rb :radix 16)))
          (check "ibz-mul-by-int-and-set-bound" (zh (ibz-mul-by-int-and-set-bound x k rb)) m)
          (check "ibz-add-int-and-set-bound" (zh (ibz-add-int-and-set-bound x (if (= k (- (expt 2 31))) 7 k) rb)) s)))))
  (each-case "mp.txt" "mp-cmpi"
    (lambda (f)
      (destructuring-bind (a y r) f
        (check "ibz-cmp-i32" (ds (ibz-cmp-i32 (z-of a) (dec y))) r))))
  (each-case "mp.txt" "mp-pow"
    (lambda (f)
      (destructuring-bind (a e r) f
        (check "ibz-pow" (zh (ibz-pow (z-of a) (dec e))) r))))
  (each-case "mp.txt" "mp-sqrt"
    (lambda (f)
      (destructuring-bind (a r) f
        (check "ibz-sqrt-floor" (zh (ibz-sqrt-floor (z-of a))) r))))
  (each-case "mp.txt" "mp-out"
    (lambda (f)
      (destructuring-bind (a nbytes bytes nd digits) f
        (let ((x (z-of a)))
          (check "ibz-to-le-bytes" (let ((n (dec nbytes))) (if (zerop n) "-" (hex (ibz-to-le-bytes x n)))) bytes)
          (check "ibz-to-digits" (let ((n (dec nd)))
                                   (if (zerop n) "-" (format nil "~(~{~x~^,~}~)" (coerce (ibz-to-digits x n) 'list))))
                 digits)))))
  (each-case "mp.txt" "mp-modu64"
    (lambda (f)
      (destructuring-bind (a d r) f
        (check "ibz-mod-u64" (ds (ibz-mod-u64 (z-of a) (dec d))) r))))
  (each-case "mp.txt" "mp-new"
    (lambda (f)
      (destructuring-bind (sx sbits set ux fu32 lbytes fle ws fdig fb fbits zero) f
        (let ((digits (if (string= ws "-") '() (mapcar (lambda (h) (parse-integer h :radix 16)) (split-on #\, ws)))))
          (check "ibz-set" (zh (ibz-set (dec sx) (dec sbits))) set)
          (check "ibz-from-u32" (zh (ibz-from-u32 (dec ux))) fu32)
          (check "ibz-from-le-bytes" (zh (ibz-from-le-bytes (bytes-of lbytes))) fle)
          (check "ibz-from-digits" (zh (ibz-from-digits digits)) fdig)
          (check "ibz-from-bits" (zh (ibz-from-bits digits (dec fb))) fbits)
          (check "ibz-zero" (zh (ibz-zero)) zero)))))
  (each-case "mp.txt" "mp-cswap"
    (lambda (f)
      (destructuring-bind (a b cond c1 c2 w1 w2) f
        (let ((x (z-of a)) (y (z-of b)))
          (ibz-cswap x y (dec cond))
          (check "ibz-cswap" (list (zh x) (zh y)) (list c1 c2))
          (let ((x (z-of a)) (y (z-of b)))
            (ibz-swap x y)
            (check "ibz-swap" (list (zh x) (zh y)) (list w1 w2)))))))
  (each-case "mp.txt" "mp-ctsh"
    (lambda (f)
      (destructuring-bind (a sh mx out r) f
        (check "ibz-ct-shift" (zh (ibz-ct-shift (z-of a) (dec sh) (dec mx) (parse-integer out :radix 16))) r))))
  (each-case "mp.txt" "mp-ctshl"
    (lambda (f)
      (destructuring-bind (a sh mx out r) f
        (check "ibz-ct-shl" (zh (ibz-ct-shl (z-of a) (dec sh) (dec mx) (parse-integer out :radix 16))) r))))
  (each-case "mp.txt" "mp-round"
    (lambda (f)
      (destructuring-bind (a p out r) f
        (check "ibz-ct-round-shift-limb"
               (zh (ibz-ct-round-shift-limb (z-of a) (parse-integer p :radix 16) (parse-integer out :radix 16))) r))))
  (each-case "mp.txt" "mp-highp"
    (lambda (f)
      (destructuring-bind (a b p out r) f
        (check "ibz-ct-highmul-p"
               (zh (ibz-ct-highmul-p (z-of a) (z-of b) (parse-integer p :radix 16) (parse-integer out :radix 16))) r))))
  (each-case "mp.txt" "mp-highs"
    (lambda (f)
      (destructuring-bind (a b sh mx out r) f
        (check "ibz-ct-highmul-s"
               (zh (ibz-ct-highmul-s (z-of a) (z-of b) (dec sh) (dec mx) (parse-integer out :radix 16))) r))))
  (each-case "mp.txt" "mp-recip"
    (lambda (f)
      (destructuring-bind (d p nr w s) f
        (multiple-value-bind (ww ss) (ibz-ct-fp-recip (z-of d) (parse-integer p :radix 16) (dec nr))
          (check "ibz-ct-fp-recip w" (zh ww) w)
          (check "ibz-ct-fp-recip s" (ds ss) s)))))
  (each-case "mp.txt" "mp-invmat"
    (lambda (f)
      (destructuring-bind (a b c d e ok r1 r2 s1 s2) f
        (let ((x1 (z-of a)) (x2 (z-of b)) (y1 (z-of c)) (y2 (z-of d)))
          (check "ibz-invmat ok" (fl (ibz-invmat x1 x2 y1 y2 (parse-integer e :radix 16))) ok)
          (check "ibz-invmat" (mapcar #'zh (list x1 x2 y1 y2)) (list r1 r2 s1 s2)))))))

(defun test-mp-nt ()
  (each-case "mpnt.txt" "mp-leg"
    (lambda (f)
      (destructuring-bind (a p r) f
        (check "ibz-legendre" (ds (ibz-legendre (z-of a) (z-of p))) r))))
  (each-case "mpnt.txt" "mp-powmod"
    (lambda (f)
      (destructuring-bind (x e p r) f
        (check "ibz-pow-mod" (zh (ibz-pow-mod (z-of x) (z-of e) (z-of p))) r))))
  (each-case "mpnt.txt" "mp-sqrtp"
    (lambda (f)
      (destructuring-bind (seed a p r af1 af2) f
        (let ((sp (split-of seed)))
          (check "ibz-sqrt-mod-p" (oz (ibz-sqrt-mod-p (z-of a) (z-of p) sp)) r)
          (check "ibz-sqrt-mod-p rng" (after sp) (format nil "~a ~a" af1 af2))))))
  (each-case "mpnt.txt" "mp-sqrtm1"
    (lambda (f)
      (destructuring-bind (seed p r af1 af2) f
        (let ((sp (split-of seed)))
          (check "ibz-sqrt-m1-mod" (oz (ibz-sqrt-m1-mod (z-of p) sp)) r)
          (check "ibz-sqrt-m1-mod rng" (after sp) (format nil "~a ~a" af1 af2))))))
  (each-case "mpnt.txt" "mp-sqrtm1v"
    (lambda (f)
      (destructuring-bind (n r) f
        (check "ibz-sqrt-m1-mod-verified" (oz (ibz-sqrt-m1-mod-verified (z-of n))) r))))
  (each-case "mpnt.txt" "mp-rand"
    (lambda (f)
      (destructuring-bind (seed lo hi r af1 af2) f
        (let ((sp (split-of seed)))
          (check "ibz-rand-interval" (oz (ibz-rand-interval (z-of lo) (z-of hi) sp)) r)
          (check "ibz-rand-interval rng" (after sp) (format nil "~a ~a" af1 af2))))))
  (each-case "mpnt.txt" "mp-randd"
    (lambda (f)
      (destructuring-bind (seed lo hi r af1 af2) f
        (let ((sp (split-of seed)))
          (check "ibz-rand-interval default domain" (oz (ibz-rand-interval (z-of lo) (z-of hi) (make-default-domain sp))) r)
          (check "ibz-rand-interval default domain rng" (after sp) (format nil "~a ~a" af1 af2))))))
  (each-case "mpnt.txt" "mp-randm"
    (lambda (f)
      (destructuring-bind (seed m r af1 af2) f
        (let ((sp (split-of seed)))
          (check "ibz-rand-interval-minm-m" (oz (ibz-rand-interval-minm-m (dec m) sp)) r)
          (check "ibz-rand-interval-minm-m rng" (after sp) (format nil "~a ~a" af1 af2))))))
  (each-case "mpnt.txt" "mp-prime"
    (lambda (f)
      (destructuring-bind (seed n reps r af1 af2) f
        (let ((sp (split-of seed)))
          (check (format nil "ibz-probab-prime ~a" n) (fl (ibz-probab-prime (z-of n) (dec reps) sp)) r)
          (check "ibz-probab-prime rng" (after sp) (format nil "~a ~a" af1 af2)))))))

;;; --- the quaternion layer, id2iso, keygen and sign -----------------------------------------

(defun el-of (f) (make-qelem (z-of (first f)) (map 'vector #'z-of (subseq f 1 5))))
(defun eh (e) (format nil "~a ~{~a~^ ~}" (zh (qelem-denom e)) (map 'list #'zh (qelem-coord e))))
(defun id-of (f) (make-qideal (z-of (first f)) (z-of (second f)) (z-of (third f))))
(defun ih (i) (format nil "~a ~a ~a" (zh (qideal-x i)) (zh (qideal-y i)) (zh (qideal-norm i))))
(defun lat-of (f)
  (let ((m (make-array '(4 4))))
    (dotimes (k 16) (setf (row-major-aref m k) (z-of (nth (1+ k) f))))
    (make-qlat (z-of (first f)) m)))
(defun m4h (m) (format nil "~{~a~^ ~}" (loop for k below 16 collect (zh (row-major-aref m k)))))
(defun lh (l) (format nil "~a ~a" (zh (qlat-denom l)) (m4h (qlat-basis l))))
(defun m2-of (f) (natrium.sqisign::m2 (z-of (first f)) (z-of (second f)) (z-of (third f)) (z-of (fourth f))))
(defun m2h (m) (format nil "~a ~a ~a ~a" (zh (aref m 0 0)) (zh (aref m 0 1)) (zh (aref m 1 0)) (zh (aref m 1 1))))
(defun join (fields) (format nil "~{~a~^ ~}" fields))
(defun alg () (natrium.sqisign::%alg))
(defun act () (natrium.sqisign::%act))

(defmacro with-fields ((&rest specs) fields &body body)
  "SPECS: (var n) consumes N fields as a list (or one string when N is 1)."
  (let ((f (gensym)))
    `(let* ((,f ,fields)
            ,@(loop for (var n) in specs
                    collect `(,var (prog1 (if (= ,n 1) (first ,f) (subseq ,f 0 ,n)) (setf ,f (nthcdr ,n ,f))))))
       ,@body)))

(defun test-quat ()
  (let ((alg (alg)))
    (each-case "quat.txt" "q-rpn"
      (lambda (f)
        (with-fields ((seed 1) (want 3) (af 2)) f
          (let ((sp (split-of seed)))
            (check "qideal-random-given-prime-norm" (ih (qideal-random-given-prime-norm (natrium.sqisign::%sec-degree) alg sp)) (join want))
            (check "qideal-random-given-prime-norm rng" (after sp) (join af))))))
    (each-case "quat.txt" "q-red"
      (lambda (f)
        (with-fields ((id 3) (want 17)) f
          (check "reduce-basis" (lh (natrium.sqisign::reduce-basis (id-of id) alg)) (join want)))))
    (each-case "quat.txt" "q-sec"
      (lambda (f)
        (with-fields ((seed 1) (id 3) (choice 1) (gen 5) (eq 3) (af 2)) f
          (let ((sp (split-of seed))
                (cop (case (dec choice) (0 (ibz-zero)) (1 (ibz-two)) (2 (ibz-set (* 3 5 7 11 13) 32)) (t nil))))
            (multiple-value-bind (g e) (qideal-small-equivalent-coprime (id-of id) cop alg sp)
              (check "small-equivalent-coprime gen" (eh g) (join gen))
              (check "small-equivalent-coprime ideal" (ih e) (join eq)))
            (check "small-equivalent-coprime rng" (after sp) (join af))))))
    (each-case "quat.txt" "q-int"
      (lambda (f)
        (with-fields ((a 3) (b 3) (want 3)) f
          (check "intersect-o0" (ih (qideal-intersect-o0 (id-of a) (id-of b) nil)) (join want)))))
    (each-case "quat.txt" "q-ints"
      (lambda (f)
        (with-fields ((a 3) (b 3) (sp 5) (want 3)) f
          (check "intersect-o0 split" (ih (qideal-intersect-o0 (id-of a) (id-of b) (el-of sp))) (join want)))))
    (each-case "quat.txt" "q-mul"
      (lambda (f)
        (with-fields ((a 3) (b 3) (want 17)) f
          (check "mul-o0" (lh (qideal-mul-o0 (id-of a) (id-of b))) (join want)))))
    (each-case "quat.txt" "q-dual"
      (lambda (f)
        (with-fields ((lat 17) (red 17) (gd 4) (ainv 16)) f
          (multiple-value-bind (r g a) (natrium.sqisign::dual-reduce-ideal (lat-of lat) alg)
            (check "dual-reduce-ideal basis" (lh r) (join red))
            (check "dual-reduce-ideal gram" (join (map 'list #'zh g)) (join gd))
            (check "dual-reduce-ideal ainv" (m4h a) (join ainv))))))
    (each-case "quat.txt" "q-bp"
      (lambda (f)
        (with-fields ((lat 17) (radius 1)) f
          (let ((want (nthcdr 18 f)))
            (multiple-value-bind (box u)
                (natrium.sqisign::bound-parallelogram (lat-of lat) (ibz-mul-2exp (z-of radius) 1) alg)
              (check "bound-parallelogram"
                     (if box (format nil "~{~a~^ ~} ~a" (map 'list #'zh box) (m4h u)) "none") (join want)))))))
    (each-case "quat.txt" "q-ball"
      (lambda (f)
        (with-fields ((seed 1) (lat 17) (radius 1) (el 5) (n 1) (af 2)) f
          (let ((sp (split-of seed)))
            (multiple-value-bind (e nn) (natrium.sqisign::qlat-sample-from-ball (lat-of lat) (z-of radius) alg sp)
              (check "sample-from-ball" (if e (format nil "~a ~a" (eh e) (zh nn)) "none none none none none none")
                     (format nil "~a ~a" (join el) n)))
            (check "sample-from-ball rng" (after sp) (join af))))))
    (each-case "quat.txt" "q-ri"
      (lambda (f)
        (with-fields ((seed 1) (n 1) (el 5) (af 2)) f
          (let ((sp (split-of seed)))
            (check "represent-integer" (let ((g (represent-integer (z-of n) alg sp))) (if g (eh g) "none none none none none")) (join el))
            (check "represent-integer rng" (after sp) (join af))))))
    (each-case "quat.txt" "q-rgn"
      (lambda (f)
        (with-fields ((seed 1) (n 1) (shift 5) (id 3) (sp* 5) (af 2)) f
          (let ((sp (split-of seed)))
            (multiple-value-bind (i s) (qideal-random-given-arbitrary-odd-norm (z-of n) (el-of shift) alg sp)
              (check "random-given-arbitrary-odd-norm"
                     (if i (format nil "~a ~a" (ih i) (eh s)) "none none none none none none none none")
                     (format nil "~a ~a" (join id) (join sp*))))
            (check "random-given-arbitrary-odd-norm rng" (after sp) (join af))))))
    (each-case "quat.txt" "q-corn"
      (lambda (f)
        (with-fields ((p 1) (x 1) (y 1)) f
          (multiple-value-bind (a b) (natrium.sqisign::cornacchia-prime (z-of p))
            (check "cornacchia-prime" (if a (format nil "~a ~a" (zh a) (zh b)) "none none") (format nil "~a ~a" x y))))))
    (each-case "quat.txt" "q-sos"
      (lambda (f)
        (with-fields ((p 1) (r 1) (x 1) (y 1)) f
          (multiple-value-bind (a b) (natrium.sqisign::dim2-sumofsquares (z-of p) (z-of r))
            (check "dim2-sumofsquares" (format nil "~a ~a" (zh a) (zh b)) (format nil "~a ~a" x y))))))
    (each-case "quat.txt" "q-d2"
      (lambda (f)
        (with-fields ((m 4) (db 1) (want 4)) f
          (check "dim2-short-basis" (m2h (natrium.sqisign::dim2-short-basis (m2-of m) (parse-integer db :radix 16))) (join want)))))))

(defun ch (e) (concatenate 'string (f2h (ec-curve-a e)) (f2h (ec-curve-c e))))
(defun bh (b) (concatenate 'string (ph (ec-basis-p b)) (ph (ec-basis-q b)) (ph (ec-basis-pmq b))))

(defun test-qlapoty ()
  (let ((alg (alg)))
    (each-case "qlap.txt" "ql-short"
      (lambda (f)
        (with-fields ((seed 1) (id 3) (g 5) (eq 5) (red 3) (af 2)) f
          (let ((sp (split-of seed)))
            (multiple-value-bind (g* e* r*) (qideal-shortest-equivalent (id-of id) alg sp)
              (check "shortest-equivalent" (format nil "~a ~a ~a" (eh g*) (eh e*) (ih r*))
                     (format nil "~a ~a ~a" (join g) (join eq) (join red))))
            (check "shortest-equivalent rng" (after sp) (join af))))))
    (each-case "qlap.txt" "ql-qlap"
      (lambda (f)
        (with-fields ((seed 1) (id 3) (want 11) (af 2)) f
          (let ((sp (split-of seed)))
            (multiple-value-bind (b1 d1 th) (qlapoty (id-of id) alg sp)
              (check "qlapoty" (if b1 (format nil "~a ~a ~a" (eh b1) (zh d1) (eh th)) (join (make-list 11 :initial-element "none")))
                     (join want)))
            (check "qlapoty rng" (after sp) (join af))))))))

(defun test-id2iso ()
  (let ((alg (alg)) (act (act)))
    (each-case "params.txt" "prm-act"
      (lambda (f)
        (check "E0 actions"
               (join (mapcar (lambda (r) (m2h (funcall (find-symbol (concatenate 'string "E0-ACTION-" (symbol-name r)) :natrium.sqisign) act)))
                             '(i j gen2 gen3 gen4)))
               (join f))))
    (each-case "id2iso.txt" "i2-ker"
      (lambda (f)
        (with-fields ((v0 1) (v1 1) (want 8)) f
          (multiple-value-bind (i s) (kernel-dlogs-to-ideal-even (vector (z-of v0) (z-of v1)) 128 alg act)
            (check "kernel-dlogs-to-ideal-even" (if i (format nil "~a ~a" (ih i) (eh s)) (join (make-list 8 :initial-element "none")))
                   (join want))))))
    (each-case "id2iso.txt" "i2-act"
      (lambda (f)
        (with-fields ((th 5) (fb 1) (want 4)) f
          (check "endomorphism-action-matrix"
                 (m2h (endomorphism-action-matrix (el-of th) (parse-integer fb :radix 16) alg act)) (join want)))))
    (each-case "id2iso.txt" "i2-iso"
      (lambda (f)
        (with-fields ((seed 1) (id 3) (cod 1) (bas 1) (b1 5) (d1 1) (af 2)) f
          (let ((sp (split-of seed)))
            (multiple-value-bind (c b beta1 d) (ideal-to-isogeny-qlapoty (id-of id) alg act sp)
              (check "ideal-to-isogeny codomain" (if c (ch c) "none") cod)
              (check "ideal-to-isogeny basis" (if c (bh b) "none") bas)
              (check "ideal-to-isogeny beta1 d1" (if c (format nil "~a ~a" (eh beta1) (zh d)) "none") (format nil "~a ~a" (join b1) d1)))
            (check "ideal-to-isogeny rng" (after sp) (join af))))))))

(defun test-quat-params ()
  (let ((alg (alg)))
    (each-case "params.txt" "prm-alg"
      (lambda (f)
        (check "quat-alg constants"
               (format nil "~a ~a ~a ~(~x ~x ~x ~x ~x ~x~) ~a" (zh (quat-alg-p alg)) (zh (natrium.sqisign::quat-alg-sqrt-p alg))
                       (zh (natrium.sqisign::quat-alg-prime-cofactor alg)) (natrium.sqisign::quat-alg-p-bits alg)
                       (natrium.sqisign::quat-alg-sqrt-p-bits alg) (natrium.sqisign::quat-alg-lambda alg)
                       (natrium.sqisign::quat-alg-primality-num-iter alg) (natrium.sqisign::quat-alg-equiv-bound-coeff alg)
                       (natrium.sqisign::quat-alg-qlapoty-used-power-of-two alg) (zh (natrium.sqisign::%sec-degree)))
               (join f))))
    (each-case "params.txt" "prm-lll"
      (lambda (f)
        (let ((c (quat-alg-lll alg)))
          (check "lll-config"
                 (join (mapcar (lambda (r) (ds (funcall (find-symbol (concatenate 'string "LLL-" (symbol-name r)) :natrium.sqisign) c)))
                               '(lambda prime-bits sqrt-p-bits norm gap-pub u-bits p-bits head l-bits d-shift e-bits block-u-bits
                                 lg-outer-its gram-tot-bits gram-work-bits nr-rounds tours hnf-bits ainv-bits basis-bits gram-bits
                                 gram-shift gram-out-bits)))
                 (join f)))))
    (each-case "params.txt" "prm-lg"
      (lambda (f)
        (check "lg-outer-its-for-round"
               (join (loop for r below 40 collect (ds (natrium.sqisign::lll-lg-outer-its-for-round (quat-alg-lll alg) r))))
               (join f))))
    (each-case "params.txt" "prm-o0" (lambda (f) (check "O0" (lh (quat-alg-o0 alg)) (join f))))
))

(defun test-quat-algebra ()
  (let ((alg (alg)))
    (macrolet ((q (name) `(function ,(intern (symbol-name name) :natrium.sqisign))))
      (each-case "qalg.txt" "qa-el"
        (lambda (f)
          (with-fields ((a 5) (b 5) (add 5) (sub 5) (mul 5) (na 1) (da 1) (nz 5) (cj 5) (ea 5) (eb 5) (eq 1)) f
            (let ((a* (el-of a)) (b* (el-of b)))
              (check "qelem-add" (eh (funcall (q qelem-add) a* b*)) (join add))
              (check "qelem-sub" (eh (funcall (q qelem-sub) a* b*)) (join sub))
              (check "qelem-mul" (eh (funcall (q qelem-mul) a* b* alg)) (join mul))
              (multiple-value-bind (n d) (funcall (q qelem-norm) a* alg)
                (check "qelem-norm" (format nil "~a ~a" (zh n) (zh d)) (format nil "~a ~a" na da)))
              (check "qelem-normalize" (eh (funcall (q qelem-normalize) a*)) (join nz))
              (check "qelem-conj" (eh (funcall (q qelem-conj) a*)) (join cj))
              (multiple-value-bind (x y) (funcall (q qelem-equal-denom) a* b*)
                (check "qelem-equal-denom" (format nil "~a ~a" (eh x) (eh y)) (format nil "~a ~a" (join ea) (join eb))))
              (check "qelem-equals" (fl (funcall (q qelem-equals) a* b*)) eq)))))
      (each-case "qalg.txt" "qa-gauss"
        (lambda (f)
          (with-fields ((g1 2) (g2 2) (gm 2) (qq 2) (rr 2) (gg 2)) f
            (let ((a (map 'vector #'z-of g1)) (b (map 'vector #'z-of g2)))
              (check "gaussian-mul" (join (map 'list #'zh (funcall (q gaussian-mul) a b))) (join gm))
              (unless (every #'ibz-zero-p b)
                (multiple-value-bind (x y) (funcall (q gaussian-euclidean-division) a b)
                  (check "gaussian-euclidean-division" (join (map 'list #'zh (concatenate 'vector x y))) (join (append qq rr)))))
              (check "gaussian-gcd" (join (map 'list #'zh (funcall (q gaussian-gcd) a b))) (join gg))))))
      (each-case "qalg.txt" "qa-rdiv"
        (lambda (f)
          (with-fields ((x 1) (y 1) (r 1)) f
            (check "rounded-div" (zh (funcall (q rounded-div) (z-of x) (z-of y))) r))))
      (each-case "qalg.txt" "qa-m2"
        (lambda (f)
          (with-fields ((e 1) (m 4) (n 4) (mm 4) (inv 4) (ok 1) (mn 4) (mul 4) (det 1) (adj 4)) f
            (let* ((e (parse-integer e :radix 16)) (m2e (ibz-mul-2exp (ibz-one) e)) (m* (m2-of m)) (n* (m2-of n)))
              (check "m2-mul-mod" (m2h (funcall (q m2-mul-mod) m* n* m2e)) (join mm))
              (multiple-value-bind (i o) (funcall (q m2-inv-mod) m* m2e)
                (check "m2-inv-mod" (format nil "~a ~a" (m2h i) (fl o)) (format nil "~a ~a" (join inv) ok)))
              (check "m2-normalize" (m2h (funcall (q m2-normalize) (natrium.sqisign::m-copy m*) e)) (join mn))
              (check "m2-mul" (m2h (funcall (q m2-mul) m* n*)) (join mul))
              (multiple-value-bind (d a) (funcall (q m2-inv-with-det-as-denom) n*)
                (check "m2-inv-with-det-as-denom" (format nil "~a ~a" (zh d) (if a (m2h a) "none none none none"))
                       (format nil "~a ~a" det (join adj))))))))
      (each-case "qalg.txt" "qa-o0"
        (lambda (f)
          (with-fields ((o 5) (coords 4) (prim 4) (content 1) (ob 4) (m 1) (red 5) (rd 17) (gram 16)) f
            (let ((o* (el-of o)))
              (multiple-value-bind (ok c) (funcall (q qlat-contains) (quat-alg-o0 alg) o*)
                (check "qlat-contains" (format nil "~a ~a" (fl ok) (join (map 'list #'zh c))) (format nil "1 ~a" (join coords))))
              (multiple-value-bind (p c) (funcall (q qelem-make-primitive) o* (quat-alg-o0 alg))
                (check "qelem-make-primitive" (format nil "~a ~a" (join (map 'list #'zh p)) (zh c)) (format nil "~a ~a" (join prim) content)))
              (check "qelem-to-o0-basis" (join (map 'list #'zh (funcall (q qelem-to-o0-basis) o*))) (join ob))
              (check "qelem-mod-o0" (eh (funcall (q qelem-mod-o0) o* (z-of m) alg)) (join red))
              (check "qlat-reduce-denom" (lh (funcall (q qlat-reduce-denom) (quat-alg-o0 alg))) (join rd))
              (check "qlat-gram" (m4h (funcall (q qlat-gram) (quat-alg-o0 alg) alg)) (join gram))))))
      (each-case "qalg.txt" "qa-odd"
        (lambda (f)
          (with-fields ((o 5) (n 1) (id 3) (sp 5)) f
            (multiple-value-bind (i s) (funcall (q qideal-create-o0-odd) (el-of o) (z-of n) alg)
              (check "qideal-create-o0-odd" (format nil "~a ~a" (ih i) (eh s)) (format nil "~a ~a" (join id) (join sp)))))))
      (each-case "qalg.txt" "qa-pow2"
        (lambda (f)
          (with-fields ((o 5) (n 1) (id 3)) f
            (let ((i (funcall (q qideal-create-o0-pow-two) (el-of o) (z-of n) alg)))
              (check "qideal-create-o0-pow-two" (if i (ih i) "none none none") (join id))))))
      (each-case "qalg.txt" "qa-inert"
        (lambda (f)
          (with-fields ((o 5) (n 1) (id 3) (inert 1)) f
            (multiple-value-bind (i in) (funcall (q qideal-create-o0-inert) (el-of o) (z-of n) alg)
              (check "qideal-create-o0-inert" (format nil "~a ~a" (ih i) (fl in)) (format nil "~a ~a" (join id) inert)))))))))

(defun test-keygen-sign ()
  ;; rand_chacha's ChaCha20Rng: the first block for the zero seed (RFC 7539 2.3.2 style, counter 0, nonce 0)
  (check "chacha20-rng zero seed"
         (hex (rng-fill (make-chacha20-rng (make-array 32 :element-type '(unsigned-byte 8) :initial-element 0)) 16))
         "76b8e0ada0f13d90405d6ae55386bd28")
  ;; fills consume whole 32-bit words: 3 + 5 bytes = bytes 0-2 then 4-8 of the stream
  (let* ((seed (make-array 32 :element-type '(unsigned-byte 8) :initial-element 7))
         (whole (rng-fill (make-chacha20-rng seed) 140))
         (r (make-chacha20-rng seed))
         (a (rng-fill r 3)) (b (rng-fill r 5)) (c (rng-fill r 128)))
    (check "chacha20-rng word-granular fills" (hex (concatenate '(vector (unsigned-byte 8)) a b c))
           (hex (concatenate '(vector (unsigned-byte 8)) (subseq whole 0 3) (subseq whole 4 9) (subseq whole 12 140)))))
  ;; Scruple's pinned golden public key (scruple/src/crypto.rs, generate_keypair_from_seed([0x42; 32]))
  (check "keygen-from-seed scruple golden pk"
         (hex (sqisign-keygen-from-seed (make-array 32 :element-type '(unsigned-byte 8) :initial-element #x42)))
         "3efeddff16d4434f6093a6bc1bffae53bdb57bb71c20dfb673dfa2545053b2ecb504853439a680661aa50641441b2559dcf17639ae3574b1d0e77e604dab527a0d3d86bf99c4ed3b51b95ee55613874bb62d08")
  (each-case "keygen.txt" "kg"
    (lambda (f)
      (destructuring-bind (seed pk sk) f
        (multiple-value-bind (pk* sk*) (sqisign-keygen-from-seed (unhex seed))
          (check "keygen-from-seed pk" (hex pk*) pk)
          (check "keygen-from-seed sk" (hex sk*) sk)
          (multiple-value-bind (skey pkey) (secret-key-from-bytes sk*)
            (check "secret-key round trip" (hex (secret-key-to-bytes skey pkey)) sk))))))
  (let ((first t))
    (each-case "sign.txt" "sg"
      (lambda (f)
        (destructuring-bind (sk msg s2 full comp rust-ok) f
          (check "rust verifies the vector" rust-ok "01")
          (multiple-value-bind (skey pk) (secret-key-from-bytes (unhex sk))
            (let ((sig (sqisign-sign-full pk skey (bytes-of msg) (make-chacha20-rng (unhex s2)))))
              (check "sign (full signature)" (if sig (hex (signature-to-bytes sig)) "none") full)
              (when sig
                (let ((c (compress-signature sig)))
                  (check "sign (compressed)" (hex (compressed-to-bytes c)) comp)
                  (check "natrium verifies the signature" (sqisign-verify-compressed pk c (bytes-of msg)) t)))))
          (when first
            (setf first nil)
            (check "sqisign-sign API" (hex (sqisign-sign (unhex sk) (bytes-of msg) :rng (make-chacha20-rng (unhex s2)))) comp)))))))

(defun run ()
  (setf *fail* 0 *pass* 0)
  (test-fp)
  (test-fp2)
  (test-ec)
  (test-ec-isogeny-and-basis)
  (test-pairing)
  (test-theta)
  (test-verify)
  (test-rng)
  (test-mp-ct)
  (test-mp)
  (test-mp-nt)
  (test-quat-params)
  (test-quat-algebra)
  (test-quat)
  (test-qlapoty)
  (test-id2iso)
  (test-keygen-sign)
  (format t "~&sqisign: ~d passed, ~d failed~%" *pass* *fail*)
  (unless (zerop *fail*) (error "sqisign: ~d failure~:p" *fail*)))
