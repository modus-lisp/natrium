;;;; fe25519-26.lisp — GF(2^255-19) on 32-bit modus: 10x26-bit FIXNUM limbs.
;;;;
;;;; Loaded instead of fe25519.lisp where a fixnum is 31 bits (feature
;;;; :MODUS-LIMB26: i386, arm32, ppc32, riscv32, 68k), with the same interface
;;;; (FE-ZERO FE-ONE FE-COPY INTEGER->FE FE->INTEGER and the FE25519-
;;;; operations), so x25519-ct.lisp and ed25519-ct.lisp run on it unchanged.
;;;;
;;;; Why: fe25519.lisp's limbs are 51 bits, a bignum on these targets, so every
;;;; field operation was bignum arithmetic.  Here value = sum h_i 2^(26 i), and
;;;; each 26x26-bit limb product is taken by the MUL26LO / MUL26HI intrinsics
;;;; (one 32x32->64 multiply each: bits [0,26) and bits 26 and up, both
;;;; fixnums), as natrium/secp256k1's fe-modus26.lisp does for its field.
;;;; Nothing conses but the result arrays.
;;;;
;;;; REPRESENTATION.  Every operation returns a WEAK element: limbs 0..8 < 2^26,
;;;; limb 9 <= 2^21, value < 2^255 + 2^13 (so < 2p), congruent to the result.
;;;; Every input is assumed weak.  FE25519-TOBYTES freezes to [0,p).  All of it
;;;; is a fixed sequence of fixnum operations: no branch, index or count depends
;;;; on a value.
;;;;
;;;; BOUNDS, because every sum must stay a fixnum (< 2^30).
;;;;   MUL: a column has at most ten products (SQ: six, see %FE-SQ-BODY); its low halves and its high
;;;;   halves are summed apart (each sum < 10*2^26 < 2^30) and carried into
;;;;   twenty 26-bit product limbs P_0..P_19 (carry < 2^5).  2^260 = 608 mod p,
;;;;   so P_(k+10) folds into limb k as MUL26LO(P,608) and into limb k+1 as
;;;;   MUL26HI(P,608) (< 2^10): every limb < 2^27.01, then %WEAK.
;;;;   ADD: limbs < 2^27.  SUB: F + 2p - G, 2p's limbs (2^27-38, 2^27-2 .. ,
;;;;   2^22-2) each above a weak limb, so no limb goes negative: < 2^28.
;;;;   %WEAK takes limbs < 2^29: a carry chain, the bits of limb 9 from 2^21 up
;;;;   (at 2^255 = 19 mod p) times 19 into limb 0, a second chain.  The second
;;;;   chain reaches limb 9 only when limbs 1..8 were all ones, and leaves them
;;;;   near zero then: hence "limb 9 <= 2^21, value < 2^255 + 2^13".

(in-package #:natrium)

(defconstant +fe-mask+ #x3FFFFFF "2^26 - 1.")
(defconstant +fe-m21+ #x1FFFFF "2^21 - 1: limb 9's width below 2^255.")

(deftype fe () '(simple-array t (10)))

#-modus
(progn                                  ; the intrinsics, for testing this file on a host Lisp
  (declaim (inline mul26lo mul26hi))
  (defun mul26lo (a b) (logand (* a b) #x3FFFFFF))
  (defun mul26hi (a b) (ash (* a b) -26)))

(declaim (inline fe-zero fe-one fe-copy))
(defun fe-zero () (make-array 10 :initial-element 0))
(defun fe-one () (let ((h (fe-zero))) (setf (aref h 0) 1) h))
(defun fe-copy (f) (let ((h (fe-zero))) (replace h f) h))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %fe-syms (prefix n)
    (loop for i below n collect (intern (format nil "~A~D" prefix i) '#:natrium))))

(defmacro %fe-chain (ls)
  "Carry the limb variables LS left to right at 26 bits; the last keeps its overflow."
  `(progn ,@(loop for (a b) on ls while b
                  collect `(setq ,b (+ ,b (ash ,a -26)) ,a (logand ,a +fe-mask+)))))

(defmacro %fe-weak-store (out &rest ls)
  "Carry ten limb VARIABLES (each < 2^29) to the weak form and store them in OUT."
  (let ((l0 (nth 0 ls)) (l9 (nth 9 ls)))
    `(let ((top 0))
       (%fe-chain ,ls)
       (setq top (ash ,l9 -21) ,l9 (logand ,l9 +fe-m21+) ,l0 (+ ,l0 (* 19 top)))
       (%fe-chain ,ls)
       (setf ,@(loop for l in ls for i from 0 append `((svref ,out ,i) ,l)))
       ,out)))

(defmacro %fe-with-limbs ((&rest names) fe &body body)
  `(let ,(loop for n in names for i from 0 collect `(,n (svref ,fe ,i))) ,@body))

;;; --- conversion ----------------------------------------------------------

(defun integer->fe (n)
  "Split N (0 <= N < 2^255 + 2^13) into radix-2^26 limbs."
  (let ((h (fe-zero)))
    (dotimes (i 10 h)
      (setf (svref h i) (logand (ash n (* -26 i)) +fe-mask+)))))

(defun fe->integer (f)
  "The integer value of F's limbs (canonical after FE25519-TOBYTES's freeze)."
  (let ((v 0))
    (loop for i from 9 downto 0 do (setf v (+ (ash v 26) (svref f i))))
    v))

(defun fe25519-frombytes (bytes)
  "Load 32 little-endian BYTES into a field element (masking bit 255)."
  (declare (type u8v bytes))
  (let ((h (fe-zero)))
    ;; limb i is bits [26i, 26i+26): of the four bytes from 26i/8, shifted right by SH = 26i mod 8.
    ;; No value reaches 2^30: the fourth byte gives only its low 2+SH bits.
    (flet ((b (k) (if (< k 32) (aref bytes k) 0)))
      (dotimes (i 10)
        (let* ((bit (* 26 i)) (k (ash bit -3)) (sh (logand bit 7)))
          (setf (svref h i)
                (logior (ash (logior (b k) (ash (b (+ k 1)) 8) (ash (b (+ k 2)) 16)) (- sh))
                        (ash (logand (b (+ k 3)) (1- (ash 1 (+ 2 sh)))) (- 24 sh)))))))
    (setf (svref h 9) (logand (svref h 9) +fe-m21+))
    h))

;;; --- add / sub -----------------------------------------------------------

(defun %fe-add-into (h f g)
  (declare (type fe h f g))
  (let ((a0 (+ (svref f 0) (svref g 0))) (a1 (+ (svref f 1) (svref g 1)))
        (a2 (+ (svref f 2) (svref g 2))) (a3 (+ (svref f 3) (svref g 3)))
        (a4 (+ (svref f 4) (svref g 4))) (a5 (+ (svref f 5) (svref g 5)))
        (a6 (+ (svref f 6) (svref g 6))) (a7 (+ (svref f 7) (svref g 7)))
        (a8 (+ (svref f 8) (svref g 8))) (a9 (+ (svref f 9) (svref g 9))))
    (%fe-weak-store h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))

(defun %fe-sub-into (h f g)
  (declare (type fe h f g))
  (let ((a0 (- (+ (svref f 0) #x7FFFFDA) (svref g 0)))
        (a1 (- (+ (svref f 1) #x7FFFFFE) (svref g 1))) (a2 (- (+ (svref f 2) #x7FFFFFE) (svref g 2)))
        (a3 (- (+ (svref f 3) #x7FFFFFE) (svref g 3))) (a4 (- (+ (svref f 4) #x7FFFFFE) (svref g 4)))
        (a5 (- (+ (svref f 5) #x7FFFFFE) (svref g 5))) (a6 (- (+ (svref f 6) #x7FFFFFE) (svref g 6)))
        (a7 (- (+ (svref f 7) #x7FFFFFE) (svref g 7))) (a8 (- (+ (svref f 8) #x7FFFFFE) (svref g 8)))
        (a9 (- (+ (svref f 9) #x3FFFFE) (svref g 9))))
    (%fe-weak-store h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))

(defun fe25519-add (f g) (%fe-add-into (fe-zero) f g))
(defun fe25519-sub (f g) "Constant-time F - G mod p." (%fe-sub-into (fe-zero) f g))

;;; --- multiply ------------------------------------------------------------

(defmacro %fe-product-body (h columns)
  "The product whose column k (k = 0..18) is the sum of the products (A B) listed in
COLUMNS' element k, reduced mod p into H.  Each column has at most ten products, and a
column's low halves and its high halves each sum below 2^30 (see BOUNDS)."
  (let* ((ls (%fe-syms "L" 19)) (hs (%fe-syms "H" 19)) (ps (%fe-syms "P" 20))
         (rs (%fe-syms "R" 10)))
    `(let (,@(loop for k below 19
                   for pairs = (nth k columns)
                   collect `(,(nth k ls) (+ ,@(loop for (a b) in pairs collect `(mul26lo ,a ,b))))
                   collect `(,(nth k hs) (+ ,@(loop for (a b) in pairs collect `(mul26hi ,a ,b)))))
           (c 0) (u 0) (v 0))
       (let (,@(loop for p in ps collect `(,p 0)))
         ;; P_k = low 26 bits of L_k + H_(k-1) + carry; two maskings keep each sum < 2^30
         ,@(loop for k below 20
                 collect `(setq u (+ ,(if (< k 19) (nth k ls) 0) c)
                                c (ash u -26)
                                u (+ (logand u +fe-mask+) ,(if (> k 0) (nth (1- k) hs) 0))
                                c (+ c (ash u -26))
                                ,(nth k ps) (logand u +fe-mask+)))
         ;; fold P_10..P_19 (at 2^260 = 608) onto limbs 0..9
         (let (,@(loop for i below 10 collect `(,(nth i rs) ,(nth i ps))))
           ,@(loop for i below 10
                   for p = (nth (+ i 10) ps)
                   collect `(setq v ,p
                                  ,(nth i rs) (+ ,(nth i rs) (mul26lo v 608))
                                  ,@(if (< i 9)
                                        `(,(nth (1+ i) rs) (+ ,(nth (1+ i) rs) (mul26hi v 608)))
                                        ;; P_19's high half lands at 2^260 once more
                                        `(,(nth 0 rs) (+ ,(nth 0 rs) (* 608 (mul26hi v 608)))))))
           (%fe-weak-store ,h ,@rs))))))

(defmacro %fe-mul-body (h fs gs)
  "F*G mod p into H, F's and G's limbs in the variables FS and GS: 100 limb products."
  `(%fe-product-body ,h ,(loop for k below 19
                               collect (loop for i from (max 0 (- k 9)) to (min k 9)
                                             collect (list (nth i fs) (nth (- k i) gs))))))

(defmacro %fe-sq-body (h fs ds)
  "F^2 mod p into H, F's limbs in the variables FS and twice them in DS: 55 limb products.
A cross product 2*f_i*f_j (i < j) is taken as D_i * f_j: D_i < 2^27, so its high half is
< 2^27 and a column's high halves (at most five of those and one square's) < 11*2^26."
  `(%fe-product-body ,h ,(loop for k below 19
                               collect (loop for i from (max 0 (- k 9)) to (min k 9)
                                             for j = (- k i)
                                             when (< i j) collect (list (nth i ds) (nth j fs))
                                             when (= i j) collect (list (nth i fs) (nth i fs))))))

(defun %fe-mul-into (h f g)
  "H = F*G mod p; H may be F or G."
  (declare (type fe h f g))
  (%fe-with-limbs (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9) f
    (%fe-with-limbs (g0 g1 g2 g3 g4 g5 g6 g7 g8 g9) g
      (%fe-mul-body h (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9) (g0 g1 g2 g3 g4 g5 g6 g7 g8 g9)))))

(defun %fe-sq-into (h f)
  "H = F^2 mod p; H may be F."
  (declare (type fe h f))
  (%fe-with-limbs (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9) f
    (let ((d0 (* 2 f0)) (d1 (* 2 f1)) (d2 (* 2 f2)) (d3 (* 2 f3)) (d4 (* 2 f4))
          (d5 (* 2 f5)) (d6 (* 2 f6)) (d7 (* 2 f7)) (d8 (* 2 f8)))
      (%fe-sq-body h (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9) (d0 d1 d2 d3 d4 d5 d6 d7 d8 nil)))))

(defun fe25519-mul (f g) "Constant-time F * G mod p." (%fe-mul-into (fe-zero) f g))
(defun fe25519-sq (f) "Constant-time F^2 mod p." (%fe-sq-into (fe-zero) f))

(defun fe25519-mul121666 (f)
  "F * 121665 mod p (the Montgomery-ladder constant a24)."
  (declare (type fe f))
  (%fe-with-limbs (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9) f
    (let ((a0 (mul26lo f0 121665))
          (a1 (+ (mul26lo f1 121665) (mul26hi f0 121665))) (a2 (+ (mul26lo f2 121665) (mul26hi f1 121665)))
          (a3 (+ (mul26lo f3 121665) (mul26hi f2 121665))) (a4 (+ (mul26lo f4 121665) (mul26hi f3 121665)))
          (a5 (+ (mul26lo f5 121665) (mul26hi f4 121665))) (a6 (+ (mul26lo f6 121665) (mul26hi f5 121665)))
          (a7 (+ (mul26lo f7 121665) (mul26hi f6 121665))) (a8 (+ (mul26lo f8 121665) (mul26hi f7 121665)))
          (a9 (+ (mul26lo f9 121665) (mul26hi f8 121665))))
      ;; f9 * 121665's high half is at 2^260 = 608 (f9 <= 2^21, so it is < 2^12)
      (setq a0 (+ a0 (* 608 (mul26hi f9 121665))))
      (let ((h (fe-zero))) (%fe-weak-store h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))))

;;; --- powers ----------------------------------------------------------------

(defun %fe-sqn (f n)
  "F^(2^N), N >= 1, in one fresh element."
  (let ((h (fe-zero)))
    (%fe-sq-into h f)
    (loop repeat (1- n) do (%fe-sq-into h h))
    h))

(defun %fe-pow-2^250-1 (z)
  "Z^(2^250-1) and Z^11, by the usual Curve25519 addition chain."
  (let* ((z2 (fe25519-sq z))                          ; 2
         (z9 (fe25519-mul (%fe-sqn z2 2) z))          ; 9
         (z11 (fe25519-mul z9 z2))                    ; 11
         (z2_5_0 (fe25519-mul (fe25519-sq z11) z9))   ; 2^5 - 1
         (z2_10_0 (fe25519-mul (%fe-sqn z2_5_0 5) z2_5_0))
         (z2_20_0 (fe25519-mul (%fe-sqn z2_10_0 10) z2_10_0))
         (z2_40_0 (fe25519-mul (%fe-sqn z2_20_0 20) z2_20_0))
         (z2_50_0 (fe25519-mul (%fe-sqn z2_40_0 10) z2_10_0))
         (z2_100_0 (fe25519-mul (%fe-sqn z2_50_0 50) z2_50_0))
         (z2_200_0 (fe25519-mul (%fe-sqn z2_100_0 100) z2_100_0))
         (z2_250_0 (fe25519-mul (%fe-sqn z2_200_0 50) z2_50_0)))
    (values z2_250_0 z11)))

(defun fe25519-invert (z)
  "Multiplicative inverse of Z (= Z^(p-2), p-2 = 2^255-21): 254 squarings, 11 products."
  (multiple-value-bind (z2_250_0 z11) (%fe-pow-2^250-1 z)
    (fe25519-mul (%fe-sqn z2_250_0 5) z11)))

(defun fe25519-pow (z e)
  "Z^E mod p for a fixed public exponent E.  (p-5)/8 (ed25519's square root) and
p-2 take addition chains; any other E square-and-multiply over its bits."
  (cond ((= e (- (ash 1 252) 3))                     ; (p-5)/8 = 2^252 - 3
         (fe25519-mul (%fe-sqn (%fe-pow-2^250-1 z) 2) z))
        ((= e (- (ash 1 255) 21)) (fe25519-invert z))
        (t (let ((result (fe-one)) (base (fe-copy z)))
             (dotimes (i (integer-length e) result)
               (when (logbitp i e) (setf result (fe25519-mul result base)))
               (setf base (fe25519-sq base)))))))

;;; --- constant-time move / swap, freeze ---------------------------------

(defun fe25519-cmov (bit f g)
  "If BIT (0/1) is 1, copy G's limbs into F; branch-free.  Mutates F."
  (declare (type fe f g))
  (let ((mask (- (logand bit 1))))
    (dotimes (i 10)
      (setf (svref f i) (logxor (svref f i) (logand mask (logxor (svref f i) (svref g i))))))))

(defun fe25519-cswap (swap f g)
  "If SWAP (0/1) is 1, exchange the limbs of F and G; branch-free.  Mutates."
  (declare (type fe f g))
  (let ((mask (- (logand swap 1))))
    (dotimes (i 10)
      (let ((tmp (logand mask (logxor (svref f i) (svref g i)))))
        (setf (svref f i) (logxor (svref f i) tmp)
              (svref g i) (logxor (svref g i) tmp))))))

(defun %fe-freeze (f)
  "F's canonical residue in [0,p), as fresh limbs.  Weak means v < 2^255 + 2^13 < 2p:
v >= p exactly when v + 19 reaches 2^255, and then v - p = v + 19 - 2^255.  Branch-free."
  (%fe-with-limbs (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) f
    (let ((q (+ a0 19)))
      ;; q: the carry of v + 19 out of bit 255 (0 or 1)
      (setq q (ash q -26) q (ash (+ a1 q) -26) q (ash (+ a2 q) -26) q (ash (+ a3 q) -26)
            q (ash (+ a4 q) -26) q (ash (+ a5 q) -26) q (ash (+ a6 q) -26) q (ash (+ a7 q) -26)
            q (ash (+ a8 q) -26) q (ash (+ a9 q) -21))
      (setq a0 (+ a0 (* 19 q)))
      (%fe-chain (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9))
      (setq a9 (logand a9 +fe-m21+))
      (let ((h (fe-zero)))
        (setf (svref h 0) a0 (svref h 1) a1 (svref h 2) a2 (svref h 3) a3 (svref h 4) a4
              (svref h 5) a5 (svref h 6) a6 (svref h 7) a7 (svref h 8) a8 (svref h 9) a9)
        h))))

(defun fe25519-tobytes (f)
  "Freeze F to its canonical residue in [0,p) and serialize to 32 LE bytes (branch-free)."
  (let ((h (%fe-freeze f)) (out (make-u8v 32)) (acc 0) (bits 0) (o 0))
    ;; each limb goes in as 16 bits then the rest, so ACC (< 2^7 between) stays < 2^23
    (flet ((put (v n)
             (setf acc (logior acc (ash v bits)) bits (+ bits n))
             (loop while (>= bits 8)
                   do (setf (aref out o) (logand acc #xFF) acc (ash acc -8) bits (- bits 8) o (1+ o)))))
      (dotimes (i 10)
        (let ((l (svref h i)))
          (put (logand l #xFFFF) 16)
          (put (ash l -16) (if (= i 9) 5 10)))))
    (setf (aref out 31) (logior (aref out 31) acc))    ; the last 7 bits
    out))
