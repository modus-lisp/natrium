;;;; sqisign/mp.lisp — the fixed-precision signed integers of the signing side.
;;;;
;;;; A port of sqisign-rs 0.6.1 src/mp (mod.rs arith.rs ct.rs div.rs gcd.rs
;;;; modq.rs prime.rs rand.rs sqrt.rs): Ibz<N>, N = *IBZ-NLIMBS* 64-bit limbs in
;;;; two's complement plus a public bound BITLEN.  Keygen and signing must
;;;; reproduce the Rust output byte for byte, and the bound decides how many
;;;; random bytes RAND-INTERVAL draws, so this port mirrors the BOUND rule of
;;;; every operation, and also its exact limb-level result where that is not
;;;; plain arithmetic (truncation, logical shifts, re-viewed bounds).
;;;;
;;;; Representation.  An IBZ carries
;;;;   VALUE   the integer the ACTIVE limbs 0 .. nlimbs(BITLEN)-1 denote, read as
;;;;           a two's complement number of 64*nlimbs(BITLEN) bits.  Rust never
;;;;           reads a bit above that width as the value, so this is exact even
;;;;           for values that do not fit BITLEN (truncations, logical shifts).
;;;;   BITLEN  the Rust `bitlen` field (IBZ-GET-BOUND).
;;;;   HI      the container limbs above the active ones (limb nlimbs(BITLEN) at
;;;;           bit 0).  Rust keeps them across copy-and-rebound operations
;;;;           (set_bound, div_2exp, mod2exp, ...) and a few operations read them
;;;;           again (invmod reads its modulus over the operands' common width;
;;;;           a raw bound change can re-activate them), so they are tracked.
;;;;           Operations that build a fresh Ibz leave HI = 0.
;;;; The reference arithmetic is variable time (Lisp integers); constant time is
;;;; not attempted, only identical results.
;;;;
;;;; Naming: Rust Ibz::foo_bar is IBZ-FOO-BAR (is_foo is IBZ-FOO-P), returning
;;;; fresh objects; the methods that mutate in Rust (set_bound, set_bound_ct,
;;;; swap, cswap, invmat) mutate their IBZ arguments here.  The free helpers of
;;;; ct.rs on machine words are CT-FOO; they take and return Lisp integers in the
;;;; range of the Rust type (u64 as 0..2^64-1, i32 as -2^31..2^31-1, ...).

(in-package #:natrium.sqisign)

(export '(*ibz-nlimbs* ibz-max-bits
          ibz ibz-p ibz-value ibz-bitlen make-ibz ibz-copy
          ibz-zero ibz-one ibz-two ibz-three ibz-set ibz-from-u32 ibz-from-bits ibz-from-digits
          ibz-from-le-bytes ibz-to-digits ibz-to-le-bytes ibz-get ibz-get-bound
          ibz-set-bound ibz-set-bound-ct ibz-with-bound ibz-with-bound-ct ibz-swap ibz-cswap
          ibz-positive-p ibz-zero-p ibz-one-p ibz-even-p ibz-odd-p ibz-neg-mask
          ibz-cmp ibz-cmp-i32 ibz= ibz/= ibz< ibz<= ibz> ibz>=
          ibz-bitsize ibz-bitsize-ct ibz-size-in-base ibz-two-adic
          ibz-add ibz-sub ibz-mul ibz-neg ibz-cneg ibz-abs ibz-div-2exp ibz-mul-2exp ibz-pow
          ibz-mul-by-int-and-set-bound ibz-add-and-set-bound ibz-add-int-and-set-bound
          ibz-mod2exp ibz-extract-u64 ibz-extract-i64
          ibz-div ibz-modulo ibz-mod-u64 ibz-divides
          ibz-gcd ibz-xgcd ibz-invmod ibz-crt ibz-legendre ibz-invmat
          ibz-sqrt-floor ibz-pow-mod ibz-sqrt-m1-mod ibz-sqrt-mod-p ibz-sqrt-m1-mod-verified
          ibz-probab-prime ibz-rand-interval ibz-rand-interval-minm-m
          ibz-ct-shift ibz-ct-shl ibz-ct-highmul-p ibz-ct-highmul-s ibz-ct-lt-mask
          ibz-ct-nonzero-mask ibz-ct-fp-recip ibz-ct-round-shift-limb
          ct-barrier ct-barrier-u32 ct-barrier-i32 ct-is-nonzero ct-is-zero ct-is-lessthan
          ct-limb-bit-length ct-mask ct-mask-bool ct-abs64 ct-shr-sat64 ct-max0 ct-negate-mask-i32
          ct-swap-u64 ct-swap-i32 ct-swap-i64 ct-select32 ct-select-u32 ct-select-u64
          ct-max ct-min ct-max-u32 ct-min-u32 ct-max-u64 ct-abs-sign-i64 ct-isqrt-32
          ct-mul-high ct-sqr-high ct-div-unsigned-nonzero))

(defvar *ibz-nlimbs* 30
  "The container size N in limbs: 30 for level I (precomp/p324_3.rs IBZ_NLIMBS).")

(declaim (inline ibz-max-bits %nl))
(defun ibz-max-bits () "MAX_BITS: the container width." (* 64 *ibz-nlimbs*))
(defun %nl (bits) "nlimbs: limbs needed for BITS bits." (ceiling bits 64))

(defconstant +u64-max+ (1- (expt 2 64)))

(defun %wrap (v bits)
  "The low BITS bits of V read as a signed two's complement integer."
  (let ((u (ldb (byte bits 0) v)))
    (if (logbitp (1- bits) u) (- u (ash 1 bits)) u)))

(declaim (inline %s32 %s64))
(defun %s32 (v) (%wrap v 32))
(defun %s64 (v) (%wrap v 64))

;;; --- the integer ------------------------------------------------------------------

(defstruct (ibz (:constructor %ibz (value bitlen &optional (hi 0))) (:copier nil))
  (value 0 :type integer)
  (bitlen 1 :type fixnum)
  (hi 0 :type integer))

(defmethod print-object ((x ibz) stream)
  (print-unreadable-object (x stream :type t)
    (format stream "~d bound ~d~:[~; hi #x~x~]" (ibz-value x) (ibz-bitlen x)
            (/= 0 (ibz-hi x)) (ibz-hi x))))

(defun %fresh (v bitlen)
  "A freshly built Ibz: active limbs V (truncated to their width), nothing above."
  (%ibz (%wrap v (* 64 (%nl bitlen))) bitlen 0))

(defun make-ibz (value bitlen)
  "The Ibz whose active limbs hold VALUE in two's complement (truncated to
   64*nlimbs(BITLEN) bits, NOT normalised to BITLEN) with bound BITLEN."
  (%fresh value bitlen))

(defun ibz-copy (x) (%ibz (ibz-value x) (ibz-bitlen x) (ibz-hi x)))

(defun %replace (dst src)
  (setf (ibz-value dst) (ibz-value src) (ibz-bitlen dst) (ibz-bitlen src) (ibz-hi dst) (ibz-hi src))
  dst)

(declaim (inline %u))
(defun %u (x)
  "The active limbs as an unsigned integer."
  (ldb (byte (* 64 (%nl (ibz-bitlen x))) 0) (ibz-value x)))

(defun %raw (x)
  "The whole container as an unsigned integer (limb i at bit 64i)."
  (logior (%u x) (ash (ibz-hi x) (* 64 (%nl (ibz-bitlen x))))))

(defun %view (raw bitlen)
  "The Ibz whose container holds RAW, with its bound field set to BITLEN as is."
  (let ((w (* 64 (%nl bitlen))))
    (%ibz (%wrap raw w) bitlen (ldb (byte (max 0 (- (ibz-max-bits) w)) w) raw))))

(defun ibz-zero () (%ibz 0 1))
(defun ibz-one () (%ibz 1 2))
(defun ibz-two () (%ibz 2 3))
(defun ibz-three () (%ibz 3 3))

(defun ibz-get-bound (x) (ibz-bitlen x))

(defun ibz-set (x bitlen)
  "Ibz::set: the low BITLEN bits of the i64 X as a signed number, bound BITLEN
   (0 counts as 1, at most 32)."
  (let ((b (if (zerop bitlen) 1 (min bitlen 32))))
    (%ibz (%wrap x b) b)))

(defun ibz-from-u32 (x)
  (ibz-set x (max 1 (min 32 (1+ (integer-length x))))))

(defun %limbs->int (limbs)
  (if (integerp limbs)
      limbs
      (let ((v 0))
        (loop for i from (1- (length limbs)) downto 0 do (setf v (logior (ash v 64) (elt limbs i))))
        v)))

(defun ibz-from-bits (source bitlen)
  "SOURCE (a sequence of u64 limbs, little-endian, or a non-negative integer)
   reduced to BITLEN bits; bound BITLEN + 1."
  (assert (and (<= 0 bitlen) (< bitlen (ibz-max-bits))) ()
          "ibz-from-bits: ~d bits do not fit ~d limbs" bitlen *ibz-nlimbs*)
  (%ibz (ldb (byte bitlen 0) (%limbs->int source)) (1+ bitlen)))

(defun ibz-from-digits (digits)
  "All the u64 limbs DIGITS (little-endian); bound 64*len + 1."
  (ibz-from-bits digits (* 64 (length digits))))

(defun ibz-from-le-bytes (bytes)
  "A non-negative integer from little-endian BYTES; bound 8*len + 1."
  (assert (< (* 8 (length bytes)) (ibz-max-bits)) ()
          "ibz-from-le-bytes: ~d bytes do not fit ~d limbs" (length bytes) *ibz-nlimbs*)
  (ibz-from-bits (le-bytes->integer bytes) (* 8 (length bytes))))

(defun ibz-to-digits (x len)
  "LEN u64 limbs (a fresh vector): the first nlimbs(bitsize) active limbs of X, then zeros."
  (let* ((n (%nl (ibz-bitsize x))) (u (ldb (byte (* 64 n) 0) (%u x)))
         (out (make-array len :element-type '(unsigned-byte 64) :initial-element 0)))
    (assert (<= n len) () "ibz-to-digits: ~d limbs do not fit ~d" n len)
    (dotimes (i n out) (setf (aref out i) (ldb (byte 64 (* 64 i)) u)))))

(defun ibz-to-le-bytes (x len)
  "LEN little-endian bytes of the active limbs (meant for non-negative X)."
  (integer->le-bytes (%u x) len))

(defun ibz-get (x) "The low 32 bits as an i32." (%s32 (ibz-value x)))

;;; --- bounds -----------------------------------------------------------------------

(defun %set-bound-copy (x bitlen)
  "set_bound / set_bound_ct (identical results): increasing sign-extends into the
   new limbs, decreasing keeps the low BITLEN bits sign-extended in the new top
   limb and leaves the limbs above untouched."
  (let* ((maxb (ibz-max-bits)) (bitlen (max 0 (min bitlen maxb))) (old (ibz-bitlen x)))
    (cond ((= bitlen old) (ibz-copy x))
          ((> bitlen old)
           (%ibz (ibz-value x) bitlen (ash (ibz-hi x) (* -64 (- (%nl bitlen) (%nl old))))))
          (t (let* ((b (max bitlen 1)) (raw (%raw x)) (w (* 64 (%nl b))))
               (%ibz (%wrap raw b) b (ldb (byte (- maxb w) w) raw)))))))

(defun ibz-set-bound (x bitlen) "Change X's bound in place (Rust set_bound); returns X." (%replace x (%set-bound-copy x bitlen)))
(defun ibz-set-bound-ct (x bitlen) "Rust set_bound_ct (same result as set_bound); mutates X." (%replace x (%set-bound-copy x bitlen)))
(defun ibz-with-bound (x bitlen) "A copy of X with the bound set." (%set-bound-copy x bitlen))
(defun ibz-with-bound-ct (x bitlen) (%set-bound-copy x bitlen))

(defun ibz-swap (a b)
  "Exchange the contents of A and B."
  (rotatef (ibz-value a) (ibz-value b)) (rotatef (ibz-bitlen a) (ibz-bitlen b)) (rotatef (ibz-hi a) (ibz-hi b))
  (values a b))

(defun %rep-mask (mask n)
  (cond ((zerop mask) 0)
        ((= mask +u64-max+) (1- (ash 1 (* 64 n))))
        (t (let ((r 0)) (dotimes (i n r) (setf r (logior (ash r 64) mask)))))))

(defun ibz-cswap (a b cond)
  "Swap A and B (whole containers and bounds) where the u64 mask COND has ones."
  (let* ((n *ibz-nlimbs*) (ra (%raw a)) (rb (%raw b))
         (tt (logand (%rep-mask cond n) (logxor ra rb)))
         (t1 (logand (%s32 cond) (logxor (ibz-bitlen a) (ibz-bitlen b)))))
    (%replace a (%view (logxor ra tt) (logxor (ibz-bitlen a) t1)))
    (%replace b (%view (logxor rb tt) (logxor (ibz-bitlen b) t1)))
    (values a b)))

;;; --- predicates and comparison --------------------------------------------------------

(defun ibz-positive-p (x) "Non-negative (zero counts)." (>= (ibz-value x) 0))
(defun ibz-zero-p (x) (zerop (ibz-value x)))
(defun ibz-one-p (x) (= 1 (ibz-value x)))
(defun ibz-even-p (x) (evenp (ibz-value x)))
(defun ibz-odd-p (x) (oddp (ibz-value x)))
(defun ibz-neg-mask (x) (if (minusp (ibz-value x)) +u64-max+ 0))

(defun ibz-cmp (a b) "-1, 0 or 1 as A's value is below, equal to or above B's."
  (let ((x (ibz-value a)) (y (ibz-value b))) (cond ((< x y) -1) ((> x y) 1) (t 0))))
(defun ibz-cmp-i32 (a y) (ibz-cmp a (ibz-set y 32)))
(defun ibz= (a b) (= (ibz-value a) (ibz-value b)))
(defun ibz/= (a b) (/= (ibz-value a) (ibz-value b)))
(defun ibz< (a b) (< (ibz-value a) (ibz-value b)))
(defun ibz<= (a b) (<= (ibz-value a) (ibz-value b)))
(defun ibz> (a b) (> (ibz-value a) (ibz-value b)))
(defun ibz>= (a b) (>= (ibz-value a) (ibz-value b)))

(defun ibz-bitsize (x) "ceil(log2(|x| + 1)), 0 for 0." (integer-length (abs (ibz-value x))))
(defun ibz-bitsize-ct (x) (integer-length (abs (ibz-value x))))

(defun ibz-size-in-base (x base)
  (if (< base 2)
      0
      (let ((n (ibz-bitsize x)) (k (1- (integer-length base))))
        (cond ((zerop n) 0)
              ((zerop (logand base (1- base))) (floor (+ n k -1) k))
              (t (1+ (floor (+ n k -1) k)))))))

(defun ibz-two-adic (x)
  "Position of the lowest set bit, 0 for 0."
  (let ((v (ibz-value x))) (if (zerop v) 0 (1- (integer-length (logand v (- v)))))))

(defun %bit-at (x i) (ldb (byte 1 i) (%u x)))

;;; --- arithmetic (arith.rs) -----------------------------------------------------------

(defun ibz-add (a b)
  "a + b; bound max + 1 (capped at the container)."
  (%fresh (+ (ibz-value a) (ibz-value b))
          (min (1+ (max (ibz-bitlen a) (ibz-bitlen b))) (ibz-max-bits))))

(defun ibz-sub (a b)
  (%fresh (- (ibz-value a) (ibz-value b))
          (min (1+ (max (ibz-bitlen a) (ibz-bitlen b))) (ibz-max-bits))))

(defun ibz-mul (a b)
  "a * b; bound = sum of bounds - 1 (capped); truncated to the result's limbs."
  (%fresh (* (ibz-value a) (ibz-value b))
          (min (+ (ibz-bitlen a) (ibz-bitlen b) -1) (ibz-max-bits))))

(defun ibz-cneg (x mask)
  "-x where the u64 MASK is all ones, x where it is zero (limbwise xor + carry); same bound."
  (let ((b (ibz-bitlen x)))
    (cond ((zerop mask) (%fresh (ibz-value x) b))
          ((= mask +u64-max+) (%fresh (- (ibz-value x)) b))
          (t (let ((n (%nl b)))
               (%fresh (+ (logxor (%u x) (%rep-mask mask n)) (logand mask 1)) b))))))

(defun ibz-neg (x) (%fresh (- (ibz-value x)) (ibz-bitlen x)))
(defun ibz-abs (x) (%fresh (abs (ibz-value x)) (ibz-bitlen x)))

(defun ibz-div-2exp (x exp)
  "floor(x / 2^EXP) by a LOGICAL shift of the active limbs (Rust multiple_shiftr):
   bound - EXP (at least 1).  A negative X whose sign bits do not reach the new
   top limb comes out as Rust has it, positive."
  (if (zerop exp)
      (ibz-copy x)
      (let* ((iexp (min exp (ibz-max-bits))) (b (ibz-bitlen x)) (n (%nl b)))
        (%view (logior (ash (%u x) (- iexp)) (ash (ibz-hi x) (* 64 n)))
               (if (< iexp b) (- b iexp) 1)))))

(defun ibz-mul-2exp (x exp)
  "x * 2^EXP truncated to the container; bound + EXP (capped)."
  (if (zerop exp)
      (ibz-copy x)
      (let* ((iexp (min exp (ibz-max-bits)))
             (out (min (+ (ibz-bitlen x) iexp) (ibz-max-bits)))
             (p (%set-bound-copy x out))
             (w (* 64 (%nl out))))
        (%view (logior (ldb (byte w 0) (ash (%u p) iexp)) (ash (ibz-hi p) w)) out))))

(defun ibz-pow (x e)
  "x^E by square-and-multiply on IBZ-MUL (bounds as Rust's chain)."
  (let ((r0 (ibz-one)) (r1 x))
    (loop until (zerop e)
          do (when (oddp e) (setf r0 (ibz-mul r0 r1)))
             (setf e (ash e -1))
             (unless (zerop e) (setf r1 (ibz-mul r1 r1))))
    r0))

(defun ibz-mul-by-int-and-set-bound (x k result-bound)
  "x * K (K an i32) over nlimbs(RESULT-BOUND) limbs, bound RESULT-BOUND."
  (let* ((n (%nl result-bound))
         (prod (ldb (byte (* 64 n) 0) (* (abs (ibz-value x)) (abs k))))
         (neg (not (eq (minusp (ibz-value x)) (minusp k)))))
    (%set-bound-copy (%fresh (if neg (- prod) prod) (* 64 n)) result-bound)))

(defun ibz-add-and-set-bound (a b result-bound) (%set-bound-copy (ibz-add a b) result-bound))
(defun ibz-add-int-and-set-bound (a k result-bound)
  (%set-bound-copy (ibz-add a (ibz-set k 32)) result-bound))

(defun ibz-mod2exp (x exp)
  "x mod 2^EXP in [0, 2^EXP); bound EXP + 1."
  (let ((r (%set-bound-copy x (1+ exp))))
    (%ibz (ldb (byte exp 0) (ibz-value x)) (ibz-bitlen r) (ibz-hi r))))

(defun ibz-extract-u64 (x offset)
  "The u64 window [2^OFFSET, 2^(OFFSET+64)) of |x|."
  (ldb (byte 64 0) (ash (ldb (byte (* 64 (%nl (ibz-bitlen x))) 0) (abs (ibz-value x))) (- offset))))

(defun ibz-extract-i64 (x offset)
  "The 63-bit window of |x| at OFFSET with x's sign."
  (let ((u (ldb (byte 63 0) (ibz-extract-u64 x offset))))
    (if (minusp (ibz-value x)) (- u) u)))

;;; --- division (div.rs) --------------------------------------------------------------

(defun ibz-div (a b)
  "Truncating division: (values quotient remainder), remainder with A's sign.
   Quotient bound a.bound, remainder bound b.bound."
  (let ((x (ibz-value a)) (y (ibz-value b)))
    (when (zerop y) (error "ibz-div: division by zero"))
    (multiple-value-bind (q r) (truncate (abs x) (abs y))
      (let ((qz (%view q (ibz-bitlen a))) (rz (%view r (ibz-bitlen b))))
        (when (not (eq (minusp x) (minusp y))) (setf qz (ibz-neg qz)))
        (when (minusp x) (setf rz (ibz-neg rz)))
        (values qz rz)))))

(defun ibz-modulo (a b)
  "a mod |b| in [0, |b|): bound b.bound, or b.bound + 1 when A was negative with
   a non-zero remainder (the fix-up addition)."
  (let ((x (ibz-value a)) (y (ibz-value b)))
    (when (zerop y) (error "ibz-modulo: division by zero"))
    (let ((res (%view (mod (abs x) (abs y)) (ibz-bitlen b))))
      (when (minusp x) (setf res (ibz-neg res)))
      (when (minusp (ibz-value res))
        (setf res (if (minusp y) (ibz-sub res b) (ibz-add res b))))
      res)))

(defun ibz-mod-u64 (a d)
  (ldb (byte 64 0) (ibz-value (ibz-modulo a (ibz-from-bits d 64)))))

(defun ibz-divides (a b) "Whether B divides A." (zerop (ibz-value (ibz-modulo a b))))

;;; --- gcd (gcd.rs): the Lehmer path decides the Bezout coefficients -------------------------

(defun %limb (x i) (ldb (byte 64 (* 64 i)) x))
(defun %trim-len (x l) (max 1 (min l (%nl (integer-length x)))))

(defun %lehmer-inner (x y)
  "Jebelean's double-digit Lehmer loop on 128-bit X >= Y: (values steps a b c d)."
  (let ((a 1) (b 0) (c 0) (d 1) (xx x) (yy y) (steps 0) (bound (expt 2 62)))
    (loop
      (when (zerop yy) (return))
      (multiple-value-bind (q rem) (floor xx yy)
        (when (>= q (expt 2 64)) (return))
        (let ((nc (- a (* q c))) (nd (- b (* q d))))
          (when (or (> (abs nc) bound) (> (abs nd) bound)) (return))
          (unless (and (>= rem (abs nd)) (>= (- yy rem) (abs (- nd d)))) (return))
          (setf a c b d c nc d nd xx yy yy rem)
          (incf steps)
          (when (zerop b) (return)))))
    (values steps a b c d)))

(defun %lehmer-combine (a u b v reslen)
  "a*u + b*v over RESLEN limbs as lehmer_combine (magnitudes added when the signs agree)."
  (let ((t1 (* (abs a) u)) (t2 (* (abs b) v)))
    (ldb (byte (* 64 reslen) 0)
         (cond ((eq (minusp a) (minusp b)) (+ t1 t2))
               ((minusp a) (- t2 t1))
               (t (- t1 t2))))))

(defun %lehmer-run (abs-a abs-b l step init)
  "The LehmerState loop over L-limb magnitudes: calls INIT with A-FIRST (|a| >= |b|),
   then STEP with (:div q) or (:mat m0 m1 m2 m3) per step.  Returns (values u a-first)."
  (let* ((abs-a (ldb (byte (* 64 l) 0) abs-a)) (abs-b (ldb (byte (* 64 l) 0) abs-b))
         (a-first (>= abs-a abs-b))
         (u (if a-first abs-a abs-b)) (v (if a-first abs-b abs-a))
         (ulen (%trim-len u l)) (vlen (%trim-len v l)))
    (funcall init a-first)
    (loop until (zerop v)
          do (multiple-value-bind (steps m0 m1 m2 m3)
                 (if (>= (- ulen vlen) 2)
                     (values 0)
                     (let ((sh (* 64 (- ulen 2))))
                       (if (>= ulen 2)
                           (%lehmer-inner (ldb (byte 128 0) (ash u (- sh))) (ldb (byte 128 0) (ash v (- sh))))
                           (%lehmer-inner (ash (%limb u 0) 64) (ash (%limb v 0) 64)))))
               (if (zerop steps)
                   (multiple-value-bind (q r) (floor u v)
                     (setf u v v r)
                     (funcall step :div q))
                   (let* ((reslen (+ (max ulen vlen) 2)) (cc (* 64 (min reslen l)))
                          (nu (%lehmer-combine m0 u m1 v reslen))
                          (nv (%lehmer-combine m2 u m3 v reslen)))
                     (setf u (ldb (byte cc 0) nu) v (ldb (byte cc 0) nv))
                     (funcall step :mat m0 m1 m2 m3))))
             (setf ulen (%trim-len u l) vlen (%trim-len v l)))
    (values u a-first)))

(defun %mul-small-signed (coef x)
  "gcd.rs mul_small_signed: bound x.bound + bitlen(|coef|) - 1 (+1 from from_bits)."
  (if (or (zerop coef) (zerop (ibz-value x)))
      (ibz-zero)
      (let* ((ac (abs coef))
             (rb (min (+ (ibz-bitlen x) (integer-length ac) -1) (1- (ibz-max-bits))))
             (prod (%ibz (ldb (byte rb 0) (* (abs (ibz-value x)) ac)) (1+ rb))))
        (if (eq (minusp coef) (minusp (ibz-value x))) prod (ibz-neg prod)))))

(defun %qz (q) "from_digits of the trimmed quotient buffer." (%ibz q (1+ (* 64 (max 1 (%nl (integer-length q)))))))

(defun ibz-gcd (a b)
  "Non-negative gcd (0 for 0, 0); bound max of the bounds."
  (if (and (ibz-zero-p a) (ibz-zero-p b))
      (ibz-zero)
      (let ((n (max (ibz-bitlen a) (ibz-bitlen b))))
        (%view (gcd (ibz-value a) (ibz-value b)) n))))

(defun ibz-xgcd (a b)
  "(values g u v) with u a + v b = g, the coefficients exactly as the Rust Lehmer
   path produces them (bounds included)."
  (let* ((n (max (ibz-bitlen a) (ibz-bitlen b))) (l (%nl n))
         (a-neg (ibz-neg-mask a)) (b-neg (ibz-neg-mask b))
         cu-a cu-b cv-a cv-b)
    (multiple-value-bind (u a-first)
        (%lehmer-run (abs (ibz-value a)) (abs (ibz-value b)) l
                     (lambda (kind &optional m0 m1 m2 m3)
                       (if (eq kind :div)
                           (let* ((qz (%qz m0))
                                  (na (ibz-sub cu-a (ibz-mul qz cv-a)))
                                  (nb (ibz-sub cu-b (ibz-mul qz cv-b))))
                             (setf cu-a cv-a cu-b cv-b cv-a na cv-b nb))
                           (let ((nua (ibz-add (%mul-small-signed m0 cu-a) (%mul-small-signed m1 cv-a)))
                                 (nva (ibz-add (%mul-small-signed m2 cu-a) (%mul-small-signed m3 cv-a)))
                                 (nub (ibz-add (%mul-small-signed m0 cu-b) (%mul-small-signed m1 cv-b)))
                                 (nvb (ibz-add (%mul-small-signed m2 cu-b) (%mul-small-signed m3 cv-b))))
                             (setf cu-a nua cv-a nva cu-b nub cv-b nvb))))
                     (lambda (a-first)
                         (if a-first
                             (setf cu-a (ibz-set 1 2) cu-b (ibz-set 0 2) cv-a (ibz-set 0 2) cv-b (ibz-set 1 2))
                             (setf cu-a (ibz-set 0 2) cu-b (ibz-set 1 2) cv-a (ibz-set 1 2) cv-b (ibz-set 0 2)))))
      (declare (ignore a-first))
      (let ((g (%view u n))
            (ua (%view (%raw cu-a) (1+ (ibz-bitsize cu-a))))
            (ub (%view (%raw cu-b) (1+ (ibz-bitsize cu-b)))))
        (values g (ibz-cneg ua a-neg) (ibz-cneg ub b-neg))))))

(defun ibz-invmod (a m)
  "The inverse of A modulo the positive M in [0, M), or NIL.  M's container is
   read over the operands' common width, hidden limbs included, as in Rust:
   for an M made from a negative by IBZ-MOD2EXP or a narrowing set-bound, and
   a wider A, the result can be wrong (a non-inverse, or NIL).  Deliberately
   copied; see UPSTREAM-NOTES.md before changing it."
  (let* ((n (max (ibz-bitlen a) (ibz-bitlen m))) (l (%nl n))
         (a-neg (ibz-neg-mask a)) cu cv)
    (let ((u (%lehmer-run (abs (ibz-value a)) (%raw m) l
                          (lambda (kind &optional m0 m1 m2 m3)
                            (if (eq kind :div)
                                (let ((ncv (ibz-sub cu (ibz-mul (%qz m0) cv))))
                                  (setf cu cv cv ncv))
                                (let ((ncu (ibz-add (%mul-small-signed m0 cu) (%mul-small-signed m1 cv)))
                                      (ncv (ibz-add (%mul-small-signed m2 cu) (%mul-small-signed m3 cv))))
                                  (setf cu ncu cv ncv))))
                          (lambda (a-first)
                            (if a-first
                                (setf cu (ibz-set 1 2) cv (ibz-set 0 2))
                                (setf cu (ibz-set 0 2) cv (ibz-set 1 2)))))))
      (let ((inv (ibz-modulo (ibz-cneg cu a-neg) m)))
        (when (= u 1) inv)))))

(defun ibz-crt (a1 a2 m1 m2)
  "x in [0, m1 m2) with x = a1 mod m1, x = a2 mod m2 (coprime positive moduli)."
  (let ((u (or (ibz-invmod m1 m2) (error "ibz-crt: moduli not coprime"))))
    (let* ((r (ibz-modulo (ibz-mul (ibz-sub a2 a1) u) m2))
           (x0 (ibz-add a1 (ibz-mul m1 r))))
      (ibz-modulo x0 (ibz-mul m1 m2)))))

(defun ibz-legendre (a p)
  "Jacobi symbol (a / p) for odd p coprime to a: -1, 0 or 1 (loops forever, as
   Rust does, when gcd(a, p) > 1 and a is not 0)."
  (if (ibz-zero-p a)
      0
      (let ((u a) (v p) (sym t))
        (loop until (ibz-one-p u)
              do (let ((u4 (mod (ibz-value u) 4)))
                   (cond ((= u4 0) (setf u (ibz-div-2exp u 2)))
                         ((= u4 2)
                          (setf u (ibz-div-2exp u 1))
                          (when (member (mod (ibz-value v) 8) '(3 5)) (setf sym (not sym))))
                         ((ibz>= u v) (setf u (ibz-sub u v)))
                         (t (when (and (= u4 3) (= 3 (mod (ibz-value v) 4))) (setf sym (not sym)))
                            (rotatef u v)))))
        (if sym 1 -1))))

(defun %invmod-2e (x e)
  "Inverse of X modulo 2^E by Newton-Hensel, or NIL for even X."
  (if (zerop e)
      (ibz-zero)
      (let ((r (ibz-one)) (prec 1))
        (loop while (< prec e)
              do (let* ((next (min (* 2 prec) e))
                        (tt (ibz-sub (ibz-two) (ibz-mul x r))))
                   (setf r (ibz-mod2exp (ibz-mul r tt) next) prec next)))
        (let ((inv (ibz-mod2exp r e)))
          (when (ibz-odd-p x) inv)))))

(defun ibz-invmat (r1 r2 s1 s2 e)
  "Invert [[r1 r2] [s1 s2]] modulo 2^E in place; returns whether the
   determinant is odd (otherwise the outputs are the reference's meaningless ones)."
  (flet ((cap (v) (if (> (ibz-bitlen v) (1+ e)) (%view (%raw v) (1+ e)) (ibz-copy v))))
    (let* ((a (cap r1)) (b (cap r2)) (c (cap s1)) (d (cap s2))
           (det (ibz-sub (ibz-mul a d) (ibz-mul b c)))
           (exists (ibz-odd-p det))
           (det-inv (if exists (%invmod-2e det e) (ibz-zero))))
      (%replace r1 (ibz-mod2exp (ibz-mul d det-inv) e))
      (%replace r2 (ibz-mod2exp (ibz-mul (ibz-neg b) det-inv) e))
      (%replace s1 (ibz-mod2exp (ibz-mul (ibz-neg c) det-inv) e))
      (%replace s2 (ibz-mod2exp (ibz-mul a det-inv) e))
      exists)))

;;; --- square root (sqrt.rs) -------------------------------------------------------

(defun ibz-sqrt-floor (x)
  "floor(sqrt(x)) for non-negative x; bound (bitsize + 1)/2 + 1."
  (let* ((u (%u x)) (b (integer-length u)))
    (if (zerop b)
        (ibz-zero)
        (let ((h (floor (1+ b) 2)))
          (%ibz (ldb (byte h 0) (isqrt u)) (1+ h))))))

;;; --- Montgomery-based modular functions (modq.rs) ------------------------------------
;;; The radix-61 Montgomery arithmetic yields canonical residues, so plain modular
;;; integer arithmetic gives the same results; only two representation effects
;;; survive: the input conversion (to_modq reads radix-61 windows up to the bound)
;;; and sqrt_m1_mod, which exponentiates a residue it never put in Montgomery form.

(defun %numwords-for (bitlen) (floor (+ bitlen 61 1) 61))

(defun %modq-input (x nw)
  "The integer to_modq(x) denotes in an NW-word context."
  (let ((k (min (ceiling (ibz-bitlen x) 61) nw)))
    (ldb (byte (* 61 k) 0) (%u x))))

(defun %powm (b e m)
  (let ((r (mod 1 m)) (b (mod b m)))
    (loop while (plusp e)
          do (when (oddp e) (setf r (mod (* r b) m)))
             (setf e (ash e -1))
             (when (plusp e) (setf b (mod (* b b) m))))
    r))

(defun %inverse-mod (a m)
  (let ((r0 m) (r1 (mod a m)) (s0 0) (s1 1))
    (loop until (zerop r1)
          do (let ((q (floor r0 r1)))
               (psetf r0 r1 r1 (- r0 (* q r1)) s0 s1 s1 (- s0 (* q s1)))))
    (mod s0 m)))

(defun ibz-pow-mod (x e p)
  "x^e mod p for odd p, 0 <= x, e < p; bound p.bound."
  (let* ((pv (ibz-value p)) (nw (%numwords-for (ibz-bitlen p))))
    (%ibz (%powm (%modq-input x nw) (%modq-input e nw) pv) (ibz-bitlen p))))

(defun ibz-sqrt-m1-mod (p rng)
  "A square root of -1 modulo the prime p = 1 mod 4: (x R^-1)^((p-1)/4) for the
   first uniform x in [0, p] that works (R = 2^(61 numwords)), drawing x from
   RNG's default domain.  NIL on randomness failure."
  (let* ((pv (ibz-value p)) (nw (%numwords-for (ibz-bitlen p)))
         (rinv (%inverse-mod (ash 1 (* 61 nw)) pv))
         (e (ash pv -2)))
    (loop
      (let ((x (ibz-rand-interval (ibz-zero) p (make-default-domain rng))))
        (unless x (return nil))
        (let ((s (%powm (* (%modq-input x nw) rinv) e pv)))
          (when (zerop (mod (1+ (* s s)) pv))
            (return (%ibz s (ibz-bitlen p)))))))))

(defun ibz-sqrt-mod-p (a p rng)
  "A square root of A modulo the odd prime P, or NIL (non-square, even P).  For
   p = 1 mod 4, Tonelli-Shanks with a non-residue drawn from RNG's default domain."
  (let* ((pv (ibz-value p)) (nw (%numwords-for (ibz-bitlen p)))
         (av (mod (%modq-input a nw) pv)))
    (case (mod pv 4)
      (3 (let ((s (%powm av (ash (1+ pv) -2) pv)))
           (when (= (mod (* s s) pv) av) (%ibz s (ibz-bitlen p)))))
      (1 (let* ((pm1 (ibz-sub p (ibz-one)))
                (s (ibz-two-adic pm1))
                (q (ibz-value (ibz-div-2exp pm1 s)))
                (qp1o2 (ash (1+ q) -1))
                z)
           (loop
             (setf z (ibz-rand-interval (ibz-one) pm1 (make-default-domain rng)))
             (unless z (return-from ibz-sqrt-mod-p nil))
             (when (= -1 (ibz-legendre z p)) (return)))
           (let* ((zv (mod (%modq-input z nw) pv))
                  (cc (%powm zv q pv)) (tt (%powm av q pv)) (rr (%powm av qp1o2 pv)) (m s))
             (loop until (= tt (mod 1 pv))
                   do (let ((tmp tt) (i 0))
                        (loop until (= tmp (mod 1 pv))
                              do (setf tmp (mod (* tmp tmp) pv))
                                 (incf i)
                                 (when (>= i m) (return-from ibz-sqrt-mod-p nil)))
                        (let ((bb cc))
                          (dotimes (k (- m i 1)) (setf bb (mod (* bb bb) pv)))
                          (setf rr (mod (* rr bb) pv))
                          (let ((bsq (mod (* bb bb) pv)))
                            (setf tt (mod (* tt bsq) pv) cc bsq m i)))))
             (%ibz rr (ibz-bitlen p)))))
      (t nil))))

(defparameter +jacobi-bases+
  '(2 3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97
    101 103 107 109 113 127 131 137 139))

(defun %find-jacobi-minus-one (n)
  "The first small base a with (a / n) = -1, for n = 1 mod 4 (prime.rs)."
  (let ((u (%u n)))
    (dolist (a +jacobi-bases+ nil)
      (if (= a 2)
          (when (= 5 (logand u 7)) (return 2))
          (let ((r (mod u a)))
            (when (and (/= r 0) (= (%powm r (ash (1- a) -1) a) (1- a)))
              (return a)))))))

(defun ibz-sqrt-m1-mod-verified (n)
  "a^((n-1)/4) mod n for the first Jacobi base a, if its square is -1; else NIL."
  (let ((a (%find-jacobi-minus-one n)))
    (when a
      (let* ((nv (ibz-value n)) (x (%powm a (ash nv -2) nv)))
        (when (zerop (mod (1+ (* x x)) nv))
          (%ibz x (ibz-bitlen n)))))))

;;; --- primality (prime.rs) -------------------------------------------------------

(defparameter +aggressive-primes+
  (coerce '(3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97
            101 103 107 109 113 127 131 137 139 149 151 157 163 167 173 179 181 191 193
            197 199 211 223 227 229 233 239 241 251 257 263 269 271 277 281 283 293 307
            311 313 317 331 337 347 349 353 359 367 373 379 383 389 397 401 409 419 421
            431 433 439 443 449 457 461 463 467 479 487 491 499 503 509 521 523 541 547
            557 563 569 571 577 587 593 599 601 607 613 617 619 631 641 643 647 653 659
            661 673 677 683 691 701 709 719 727 733 739 743 751 757 761 769 773 787 797
            809 811 821 823 827 829 839 853 857 859 863 877 881 883 887 907 911 919 929
            937 941 947 953 967 971 977 983 991 997 1009 1013 1019 1021)
          'vector))

(defun %sieve (n bound)
  "NIL when a small odd prime <= BOUND divides N (N itself excepted when N has <= 32 bits)."
  (let ((small (<= (integer-length n) 32)))
    (loop for q across +aggressive-primes+
          while (<= q bound)
          never (and (zerop (mod n q)) (not (and small (= n q)))))))

(defun %jacobi-u64 (a n)
  (if (or (zerop n) (evenp n))
      0
      (let ((a (mod a n)) (sign 1))
        (loop until (zerop a)
              do (loop while (evenp a)
                       do (setf a (ash a -1))
                          (when (member (logand n 7) '(3 5)) (setf sign (- sign))))
                 (rotatef a n)
                 (when (and (= 3 (logand a 3)) (= 3 (logand n 3))) (setf sign (- sign)))
                 (setf a (mod a n)))
        (if (= n 1) sign 0))))

(defun %mr-round (n d s base)
  (let ((x (%powm base d n)) (m1 (1- n)))
    (cond ((or (= x 1) (= x m1)) t)
          (t (loop repeat (1- s)
                   do (setf x (mod (* x x) n))
                      (when (= x m1) (return-from %mr-round t))
                      (when (= x 1) (return-from %mr-round nil)))
             nil))))

(defun %strong-lucas (n)
  (when (= n (expt (isqrt n) 2)) (return-from %strong-lucas nil))
  (let ((dabs 5) q)
    (loop
      (let ((r (mod n dabs)))
        (when (zerop r) (return-from %strong-lucas nil))
        (let ((j (%jacobi-u64 r dabs)))
          (when (zerop j) (return-from %strong-lucas nil))
          (when (= j -1)
            (setf q (if (logtest dabs 2) (1+ (ash dabs -2)) (- (ash dabs -2))))
            (return))))
      (incf dabs 2)
      (when (> dabs 1000001) (return-from %strong-lucas nil)))
    (let* ((np1 (1+ n)) (s (1- (integer-length (logand np1 (- np1))))) (d (ash np1 (- s)))
           (u 1) (v 1) (qk (mod q n)) (half (ash (1+ n) -1)))
      (flet ((dbl () (setf v (mod (- (* v v) (* 2 qk)) n) qk (mod (* qk qk) n))))
        (loop for pos from (- (integer-length d) 2) downto 0
              do (let ((u2 (mod (* u v) n)))
                   (dbl)
                   (setf u u2)
                   (when (logbitp pos d)
                     (let ((old-u u))
                       (setf u (mod (* (+ u v) half) n)
                             v (mod (+ u (* -2 q old-u)) n)
                             qk (mod (* qk q) n))))))
        (when (zerop u) (return-from %strong-lucas t))
        (dotimes (r s nil)
          (when (zerop v) (return t))
          (when (< (1+ r) s) (dbl)))))))

(defun %bpsw (n reps rng)
  (let ((nv (ibz-value n)) (modqbits (1- (ibz-max-bits))))
    (cond ((< nv 2) nil)
          ((or (= nv 2) (= nv 3)) t)
          ((evenp nv) nil)
          (t
           (let ((bound (cond ((< modqbits 1200) 509) ((< modqbits 1800) 1021) (t 509))))
             (cond ((not (%sieve nv bound)) nil)
                   ((and (<= (integer-length nv) 32) (<= nv bound)) t)
                   (t
                    (let* ((s (1- (integer-length (logand (1- nv) (- 1 nv))))) (d (ash (1- nv) (- s))))
                      (and (%mr-round nv d s 2)
                           (%strong-lucas nv)
                           (let ((extra (max 0 (- reps 24))) (n-m2 (ibz-sub n (ibz-two))))
                             (dotimes (i extra t)
                               (let ((a (ibz-rand-interval (ibz-two) n-m2 (make-default-domain rng))))
                                 (unless (and a (%mr-round nv d s (mod (%modq-input a (%numwords-for (ibz-bitlen n))) nv)))
                                   (return nil))))))))))))))

(defun ibz-probab-prime (x reps rng)
  "Probable prime: sieve, Miller-Rabin base 2, strong Lucas-Selfridge, then
   max(REPS - 24, 0) Miller-Rabin rounds with bases from RNG's default domain."
  (let ((arg x))
    (when (ibz-positive-p x)
      (let ((actual (ibz-bitsize x)))
        (when (< (1+ actual) (ibz-bitlen x))
          (setf arg (ibz-from-bits (%u x) actual)))))
    (%bpsw arg reps rng)))

;;; --- sampling (rand.rs) ---------------------------------------------------------------

(defun ibz-rand-interval (a b rng)
  "Uniform in [A, B] from b.bound + 64 random bits, i.e. ceil((b.bound + 64) / 8)
   bytes of RNG's primary stream; bound b.bound.  NIL on randomness failure."
  (let* ((bma (ibz-add (ibz-sub b a) (ibz-one)))
         (numbits (+ (ibz-bitlen b) 64)))
    (assert (<= (1+ (floor numbits 64)) *ibz-nlimbs*) () "ibz-rand-interval: bound ~d too large" (ibz-bitlen b))
    (let ((bytes (rng-fill rng (ceiling numbits 8))))
      (when bytes
        (let* ((tz (%ibz (ldb (byte numbits 0) (le-bytes->integer bytes)) (1+ numbits)))
               (tz (ibz-modulo (ibz-add tz bma) bma)))
          (%set-bound-copy (ibz-add a tz) (ibz-bitlen b)))))))

(defun ibz-rand-interval-minm-m (m rng)
  "Uniform in [-M, M] for a small positive M; bound 32."
  (let* ((mm (ibz-set m 32))
         (r (ibz-rand-interval (ibz-zero) (ibz-add mm mm) rng)))
    (when r (%set-bound-copy (ibz-sub r mm) 32))))

;;; --- the constant-time fixed-point layer (ct.rs) ---------------------------------------

(defun ct-barrier (x) x)
(defun ct-barrier-u32 (x) x)
(defun ct-barrier-i32 (x) x)
(defun ct-is-nonzero (x) (if (zerop x) 0 1))
(defun ct-is-zero (x) (if (zerop x) 1 0))
(defun ct-is-lessthan (x y) (if (< x y) 1 0))
(defun ct-limb-bit-length (x) (integer-length x))
(defun ct-mask (c) (if (zerop c) 0 +u64-max+))
(defun ct-mask-bool (b) (if b +u64-max+ 0))
(defun ct-abs64 (x) "|x| of an i64 as a u64 (i64::MIN gives 2^63)." (ldb (byte 64 0) (abs x)))
(defun ct-shr-sat64 (x s) (if (< s 64) (ash x (- s)) 0))
(defun ct-max0 (e) (max e 0))
(defun ct-negate-mask-i32 (m x) "((x as u32 ^ m) - m) as i32." (%s32 (- (logxor (ldb (byte 32 0) x) m) m)))
(defun ct-swap-u64 (m a b) (let ((tt (logand (logxor a b) m))) (values (logxor a tt) (logxor b tt))))
(defun ct-swap-i32 (m a b) (let ((tt (logand (logxor a b) (%s32 m)))) (values (logxor a tt) (logxor b tt))))
(defun ct-swap-i64 (m a b) (let ((tt (logand (logxor a b) (%s64 m)))) (values (logxor a tt) (logxor b tt))))
(defun ct-select32 (c a b) (if c a b))
(defun ct-select-u32 (c a b) (if c a b))
(defun ct-select-u64 (c a b) (if c a b))
(defun ct-max (a b) (if (> a b) a b))
(defun ct-min (a b) (if (< a b) a b))
(defun ct-max-u32 (a b) (if (> a b) a b))
(defun ct-min-u32 (a b) (if (< a b) a b))
(defun ct-max-u64 (a b) (if (> a b) a b))
(defun ct-abs-sign-i64 (x) "(values |x| sign), sign 1 when negative." (values (ct-abs64 x) (if (minusp x) 1 0)))
(defun ct-isqrt-32 (n) (isqrt n))
(defun ct-mul-high (a b) "High 64 bits of the signed 128-bit product (an i64)." (ash (* a b) -64))
(defun ct-sqr-high (a) "High 64 bits of a*a as a u64." (ldb (byte 64 0) (ash (* a a) -64)))

(defun ct-div-unsigned-nonzero (x y)
  "The restoring division of ct.rs, bit for bit (64-bit wrapping included)."
  (let ((q 0) (r 0))
    (loop for i from 63 downto 0
          do (setf r (ldb (byte 64 0) (logior (ash r 1) (ldb (byte 1 i) x))))
             (let* ((diff (ldb (byte 64 0) (- r y)))
                    (nr (logxor r +u64-max+))
                    (borrow (ash (logior (logand nr y) (logand (logior nr y) diff)) -63))
                    (m (ldb (byte 64 0) (- (- 1 borrow)))))
               (setf r (logior (logand diff m) (logand r (logxor m +u64-max+)))
                     q (ldb (byte 64 0) (logior (ash q 1) (logand 1 m))))))
    q))

(defun %div128-by64 (xhi xlo y)
  (let ((rlo xhi) (q 0))
    (loop for i from 63 downto 0
          do (let ((rhi (ash rlo -63)))
               (setf rlo (ldb (byte 64 0) (logior (ash rlo 1) (ldb (byte 1 i) xlo))))
               (let* ((ge (logior rhi (- 1 (ct-is-lessthan rlo y))))
                      (m (ldb (byte 64 0) (- ge))))
                 (setf rlo (ldb (byte 64 0) (- rlo (logand y m)))
                       q (ldb (byte 64 0) (logior (ash q 1) ge))))))
    q))

(defun %shift-stages (max-shift) (integer-length (ash max-shift -6)))

(defun %shift-ct (tu nwords shift max-shift)
  "shift_ct on an NWORDS-limb unsigned TU: left for SHIFT >= 0, arithmetic right
   otherwise; the word part of |SHIFT| only reaches as far as MAX-SHIFT's ladder."
  (let* ((w (* 64 nwords)) (mag (abs shift))
         (eff (+ (* 64 (ldb (byte (%shift-stages max-shift) 0) (ash mag -6))) (logand mag 63))))
    (ldb (byte w 0) (if (minusp shift) (ash (%wrap tu w) (- eff)) (ash tu eff)))))

(defun %narrow (u out-bitlen)
  "wide_to_ibz_bound: the low nlimbs(OUT-BITLEN) limbs of U, bound OUT-BITLEN."
  (let ((nout (%nl out-bitlen)))
    (%set-bound-copy (%fresh (ldb (byte (* 64 nout) 0) u) (* 64 nout)) out-bitlen)))

(defun ibz-ct-shift (x shift max-shift out-bitlen)
  "x << SHIFT (SHIFT >= 0) or x >> -SHIFT (arithmetic), |SHIFT| <= MAX-SHIFT,
   truncated to OUT-BITLEN."
  (let* ((work (max (ibz-bitlen x) out-bitlen)) (nwords (%nl work))
         (tz (%set-bound-copy x work)) (raw (%raw tz)) (w (* 64 nwords))
         (s (%shift-ct (ldb (byte w 0) raw) nwords shift max-shift)))
    (%set-bound-copy (%view (logior s (ash (ash raw (- w)) w)) (* 64 (%nl out-bitlen))) out-bitlen)))

(defun ibz-ct-shl (x shift max-shift out-bitlen)
  "x << SHIFT for SHIFT >= 0 (word part limited by MAX-SHIFT's ladder), truncated to OUT-BITLEN."
  (let* ((work (max (ibz-bitlen x) out-bitlen)) (nwords (%nl work))
         (tz (%set-bound-copy x work)) (raw (%raw tz)) (w (* 64 nwords))
         (eff (+ (* 64 (ldb (byte (%shift-stages max-shift) 0) (ash shift -6))) (logand shift 63)))
         (s (ldb (byte w 0) (ash (ldb (byte w 0) raw) eff))))
    (%set-bound-copy (%view (logior s (ash (ash raw (- w)) w)) (* 64 (%nl out-bitlen))) out-bitlen)))

(defun %wide-nwords (a b) (+ (%nl (ibz-bitlen a)) (%nl (ibz-bitlen b)) 1))

(defun ibz-ct-highmul-p (a b p out-bitlen)
  "floor(a b / 2^P) (P >= 0 public), bound OUT-BITLEN."
  (let ((nwords (%wide-nwords a b)))
    (%narrow (ldb (byte (* 64 nwords) 0) (ash (* (ibz-value a) (ibz-value b)) (- p))) out-bitlen)))

(defun ibz-ct-highmul-s (a b shift max-shift out-bitlen)
  "a b shifted by SHIFT as IBZ-CT-SHIFT does, bound OUT-BITLEN."
  (let ((nwords (%wide-nwords a b)))
    (%narrow (%shift-ct (ldb (byte (* 64 nwords) 0) (* (ibz-value a) (ibz-value b))) nwords shift max-shift)
             out-bitlen)))

(defun ibz-ct-lt-mask (a b) (if (< (ibz-value a) (ibz-value b)) +u64-max+ 0))
(defun ibz-ct-nonzero-mask (x) (if (zerop (ibz-value x)) 0 +u64-max+))

(defun ibz-ct-fp-recip (d p nrounds)
  "Newton reciprocal of d > 0: (values W s) with W ~ 2^(P+s)/d, s = bitsize(d)."
  (let* ((s (ibz-bitsize-ct d)) (wbits (+ p 4))
         (dn (ibz-ct-shift d (- p s) (max p (ibz-bitlen d)) wbits))
         (q64 (%div128-by64 #x7FFFFFFFFFFFFFFF +u64-max+ (ibz-extract-u64 dn (- p 64))))
         (w (ibz-ct-shl (ibz-from-digits (list q64)) (- p 63) (- p 63) wbits))
         (two-scaled (ibz-with-bound-ct (ibz-mul-2exp (ibz-set 1 2) (1+ p)) (+ wbits 2))))
    (dotimes (i nrounds)
      (let* ((tt (ibz-with-bound-ct (ibz-ct-highmul-p dn w p wbits) (+ wbits 2)))
             (u (ibz-sub two-scaled tt)))
        (setf w (ibz-ct-highmul-p w u p wbits))))
    (values (ibz-with-bound-ct w wbits) s)))

(defun ibz-ct-round-shift-limb (x p out-bitlen)
  "round(x / 2^P), ties up, P and OUT-BITLEN multiples of 64; bound OUT-BITLEN."
  (let* ((pl (floor p 64)) (nq (floor out-bitlen 64))
         (xu (%u (%set-bound-copy x (* 64 (+ pl nq)))))
         (round (if (plusp pl) (ldb (byte 1 (1- p)) xu) 0)))
    (%fresh (ldb (byte (* 64 nq) 0) (+ (ash xu (- p)) round)) out-bitlen)))
