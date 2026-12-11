;;;; fe-modus26.lisp — the limb field layer on 32-bit modus: 10x26-bit FIXNUM limbs.
;;;;
;;;; Loaded instead of fe-modus.lisp where a fixnum is 31 bits (feature
;;;; :MODUS-LIMB26, set by natrium.asd: i386, arm32, ppc32, riscv32, 68k), and
;;;; supplies the same interface — FE, MKFE, FMUL! FSQR! FADD! FSUB! FDBL!
;;;; FCOPY! FZERO? I->FE I->FE! F->I, NMUL!/NSQR! with *NR* *NR2*, NAF-INTO /
;;;; WNAF-INTO, and the limb shape +NLIMBS+ / +LIMB-BITS+ / +LIMB-MASK+ that
;;;; ct.lisp and secret.lisp read.
;;;;
;;;; Why: on these targets a 52-bit limb is a bignum, and %MUL-SPLIT is native
;;;; only on 64-bit modus, so fe-modus.lisp ran every field operation through
;;;; bignum arithmetic.  This is libsecp256k1's field_10x26 layout: value =
;;;; sum n_i 2^(26 i), and each 26x26-bit limb product is taken by the MUL26LO /
;;;; MUL26HI intrinsics (one 32x32->64 multiply each, bits [0,26) and bits 26
;;;; and up, both fixnums).  Nothing conses but the arrays themselves.
;;;;
;;;; REPRESENTATION.  Every operation returns a WEAKLY NORMALIZED element: limbs
;;;; 0..8 < 2^26 and limb 9 <= 2^22, so the value is < 2^256 + 2^234 < 2p,
;;;; congruent to the result mod p.  Every input is assumed weakly normalized.
;;;; FZERO? and F->I normalize fully.  All of it is a fixed sequence of fixnum
;;;; operations — no branch, index or count depends on a value — as in
;;;; fe-modus.lisp.
;;;;
;;;; BOUNDS, because every sum must stay a fixnum (< 2^30).
;;;;   FMUL!: limb products < 2^52, so each MUL26LO/HI result is < 2^26 and a
;;;;   column of at most ten of them sums below 10*2^26 < 2^30.  Columns are
;;;;   carried as they are formed into twenty 26-bit product limbs P_0..P_19
;;;;   (the masked halves sum below 2^27; the carry is a few bits).  2^260 mod p
;;;;   = R1*2^26 + R0 with R0 = #x3D10, R1 = 2^10, so P_(k+10) folds into limb
;;;;   k as MUL26LO(P,R0), into limb k+1 as MUL26HI(P,R0) + (P mod 2^16)*2^10,
;;;;   and into limb k+2 as P >> 16: every limb stays below 4*2^26.  What lands
;;;;   at 2^260 and 2^286 folds the same way once more, then a carry pass and
;;;;   one fold of the part at 2^256 by C = 2^256 mod p = 2^6*2^26 + 977 leave
;;;;   the weak form.
;;;;   FADD!/FSUB!: limbs < 2^29 (FSUB! adds 4p limb-wise, each limb of which is
;;;;   larger than the matching limb of a weak element).

(in-package #:secp256k1-fast)

(defconstant +nlimbs+ 10)
(defconstant +limb-bits+ 26)
(defconstant +limb-mask+ #x3FFFFFF "2^26 - 1.")
(defconstant +m22+ #x3FFFFF "2^22 - 1: the top limb's width.")
(defconstant +fe-c+ #x1000003D1 "2^256 mod p.")

(deftype fe () '(simple-array t (10)))
(defun mkfe () (make-array 10 :initial-element 0))

(defvar *fmul-scratch* nil)
(defvar *mont-scratch* nil)

(defmacro %lo (a b) `(mul26lo ,a ,b))
(defmacro %hi (a b) `(mul26hi ,a ,b))

(defmacro %carry26 (from to)
  "Move FROM's bits above 26 into TO."
  `(setq ,to (+ ,to (ash ,from -26)) ,from (logand ,from +limb-mask+)))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %syms (prefix n)
    (loop for i below n collect (intern (format nil "~A~D" prefix i) '#:secp256k1-fast))))

(defmacro %chain (ls)
  "Carry the limb variables LS left to right; the last keeps its overflow."
  `(progn ,@(loop for (a b) on ls while b collect `(%carry26 ,a ,b))))

(defmacro %weak-normalize (&rest ls)
  "Carry ten limb VARIABLES (each < 2^29) to the weak form."
  (let ((l0 (nth 0 ls)) (l1 (nth 1 ls)) (l9 (nth 9 ls)))
    `(let ((top 0))
       (%chain ,ls)
       (setq top (ash ,l9 -22) ,l9 (logand ,l9 +m22+))
       ;; top * C, C = 2^6 * 2^26 + 977
       (setq ,l0 (+ ,l0 (* top 977)) ,l1 (+ ,l1 (* top 64)))
       (%chain ,ls))))

(defmacro %store (out &rest ls)
  `(progn (setf ,@(loop for l in ls for i from 0 append `((svref ,out ,i) ,l))) ,out))

(defmacro %with-limbs ((&rest names) fe &body body)
  `(let ,(loop for n in names for i from 0 collect `(,n (svref ,fe ,i)))
     ,@body))

(defmacro %product-limbs (as bs ps)
  "Set the twenty variables PS to the 26-bit limbs of (sum AS) * (sum BS), each
   limb list being ten variables < 2^26 (limb 9 <= 2^22).  Column k's low halves
   and high halves are summed separately (each < 10*2^26) and carried at once."
  (let ((n (length as)))
    `(let ((c 0) (hp 0) (lk 0) (hk 0) (s 0))
       ,@(loop for k below (* 2 n)
               for pairs = (loop for i below n for j = (- k i)
                                 when (and (>= j 0) (< j n)) collect (list (nth i as) (nth j bs)))
               append
               `((setq lk ,(if pairs `(+ ,@(loop for (a b) in pairs collect `(%lo ,a ,b))) 0)
                       hk ,(if pairs `(+ ,@(loop for (a b) in pairs collect `(%hi ,a ,b))) 0))
                 (setq s (+ (logand lk +limb-mask+) (logand hp +limb-mask+) c))
                 (setq ,(nth k ps) (logand s +limb-mask+)
                       c (+ (ash s -26) (ash lk -26) (ash hp -26))
                       hp hk))))))

;;; --- multiply -------------------------------------------------------------
(defmacro %fmul-body (out a b)
  (let ((as (%syms "A" 10)) (bs (%syms "B" 10)) (ps (%syms "P" 20)) (us (%syms "U" 12)))
    `(%with-limbs ,as ,a
       (%with-limbs ,bs ,b
         (let (,@(loop for p in ps collect `(,p 0)))
           (%product-limbs ,as ,bs ,ps)
           ;; fold P_10..P_19 (weight 2^260 and up) by 2^260 mod p = 2^10*2^26 + #x3D10
           (let* (,@(loop for k below 12
                          collect `(,(nth k us)
                                    (+ ,@(when (< k 10) (list (nth k ps)))
                                       ,@(when (< (+ k 10) 20) `((%lo ,(nth (+ k 10) ps) #x3D10)))
                                       ,@(when (<= 10 (+ k 9) 19)
                                           `((%hi ,(nth (+ k 9) ps) #x3D10)
                                             (ash (logand ,(nth (+ k 9) ps) #xFFFF) 10)))
                                       ,@(when (<= 10 (+ k 8) 19) `((ash ,(nth (+ k 8) ps) -16)))
                                       0))))
             ;; U10 (< 2^27) and U11 (< 2^10) sit at 2^260 and 2^286: fold once more
             (setq ,(nth 0 us) (+ ,(nth 0 us) (%lo ,(nth 10 us) #x3D10))
                   ,(nth 1 us) (+ ,(nth 1 us) (%hi ,(nth 10 us) #x3D10)
                                  (ash (logand ,(nth 10 us) #xFFFF) 10) (* ,(nth 11 us) #x3D10))
                   ,(nth 2 us) (+ ,(nth 2 us) (ash ,(nth 10 us) -16) (ash ,(nth 11 us) 10)))
             (%weak-normalize ,@(subseq us 0 10))
             (%store ,out ,@(subseq us 0 10))))))))

(defun fmul! (out a b)
  "OUT = A*B mod p (weak).  OUT may be A or B."
  (declare (type (simple-array t (10)) out a b))
  (%fmul-body out a b))

(defun fsqr! (out a)
  "OUT = A^2 mod p (weak)."
  (declare (type (simple-array t (10)) out a))
  (%fmul-body out a a))

;;; --- add / sub ------------------------------------------------------------
(defmacro %limbwise (out a b op &optional consts)
  (let ((ls (%syms "L" 10)))
    `(let (,@(loop for l in ls for i from 0
                   collect `(,l ,(if consts
                                     `(,op (+ (svref ,a ,i) ,(nth i consts)) (svref ,b ,i))
                                     `(,op (svref ,a ,i) (svref ,b ,i))))))
       (%weak-normalize ,@ls)
       (%store ,out ,@ls))))

(defun fadd! (out a b)
  "OUT = A+B mod p (weak)."
  (declare (type (simple-array t (10)) out a b))
  (%limbwise out a b +))

(defun fsub! (out a b)
  "OUT = A-B mod p (weak): A + 4p - B limb-wise, every limb non-negative."
  (declare (type (simple-array t (10)) out a b))
  (%limbwise out a b - #.(let ((p (- (ash 1 256) (ash 1 32) 977)))
                           (loop for i below 10
                                 collect (* 4 (if (< i 9) (ldb (byte 26 (* 26 i)) p) (ash p -234)))))))

(defun fdbl! (out a) (fadd! out a a))

(defun fcopy! (out a)
  (declare (type (simple-array t (10)) out a))
  (dotimes (i 10 out) (setf (svref out i) (svref a i))))

;;; --- normalization --------------------------------------------------------
(defmacro %full-normalize (&rest ls)
  "Reduce ten weak limb VARIABLES to the canonical value in [0, p), branch-free:
   V >= p exactly when V + C reaches 2^256, and then V - p is V + C - 2^256."
  (let ((ws (%syms "W" 10)))
    `(let (,@(loop for w in ws for l in ls collect `(,w ,l)) (mask 0))
       (setq ,(nth 0 ws) (+ ,(nth 0 ws) 977) ,(nth 1 ws) (+ ,(nth 1 ws) 64))
       (%chain ,ws)
       (setq mask (- (ash ,(nth 9 ws) -22))      ; all-ones iff V + C >= 2^256
             ,(nth 9 ws) (logand ,(nth 9 ws) +m22+))
       (setq ,@(loop for l in ls for w in ws
                     append `(,l (logxor ,l (logand mask (logxor ,l ,w)))))))))

(defun fzero? (a)
  "True if A is 0 mod p."
  (declare (type (simple-array t (10)) a))
  (%with-limbs (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9) a
    (%full-normalize l0 l1 l2 l3 l4 l5 l6 l7 l8 l9)
    (zerop (logior l0 l1 l2 l3 l4 l5 l6 l7 l8 l9))))

(defun i->fe! (out x)
  "OUT = the low 256 bits of the integer X, as limbs."
  (declare (type (simple-array t (10)) out))
  (dotimes (i 9) (setf (svref out i) (ldb (byte 26 (* 26 i)) x)))
  (setf (svref out 9) (ldb (byte 22 234) x))
  out)

(defun i->fe (x) (i->fe! (mkfe) x))

(defun f->i (a)
  "The canonical integer value of A, in [0, p)."
  (declare (type (simple-array t (10)) a))
  (%with-limbs (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9) a
    (%full-normalize l0 l1 l2 l3 l4 l5 l6 l7 l8 l9)
    (let ((v 0))
      (loop for l in (list l9 l8 l7 l6 l5 l4 l3 l2 l1 l0) do (setq v (logior (ash v 26) l)))
      v)))

;;; --- Montgomery multiplication mod n --------------------------------------
;;; NMUL! is a*b*R^-1 mod n with R = 2^260, the same R as fe-modus.lisp (so
;;; *NR* / *NR2* hold the same values).  The product is carried into twenty
;;; 26-bit limbs as in FMUL!; then ten rounds each add m*n*2^(26 i) with
;;; m = P_i * n' mod 2^26 (n' = -n^-1 mod 2^26), which clears limb i, carrying
;;; across the eleven limbs the round touches (each sum < 2^28), so no limb grows.
;;; The result P_10..P_19 is < 2n and loses n by a masked subtract.
(defconstant +n-prime+ #x188B13F "-n^-1 mod 2^26.")
(defvar *nR*  (i->fe #x14551231950B75FC4402DA1732FC9BEBF0))   ; 2^260 mod n = mont(1)
(defvar *nR2* (i->fe #x671CD581C69BC5E697F5E45BCD07C73B97594894FD6E33E4C8EE180C268B3B23)) ; 2^520 mod n

(defmacro %nmul-body (out a b)
  (let* ((nl '(#x364141 #x97A334 #x203BBFD #x39ABD22 #x2BAAEDC
               #x3FFFFFF #x3FFFFFF #x3FFFFFF #x3FFFFFF #x3FFFFF))
         (as (%syms "A" 10)) (bs (%syms "B" 10)) (ps (%syms "P" 21))
         (rs (subseq ps 10 20)) (ds (%syms "D" 10)))
    `(%with-limbs ,as ,a
       (%with-limbs ,bs ,b
         (let (,@(loop for v in ps collect `(,v 0)) (m 0) (mask 0) (c 0) (s 0)
               ,@(loop for v in ds collect `(,v 0)))
           (%product-limbs ,as ,bs ,(subseq ps 0 20))
           ,@(loop for i below 10 append
               `((setq m (%lo ,(nth i ps) +n-prime+) c 0)
                 ,@(loop for j below 10 for nj in nl
                         collect `(setq s (+ ,(nth (+ i j) ps) (%lo m ,nj) c)
                                        ,(nth (+ i j) ps) (logand s +limb-mask+)
                                        c (+ (ash s -26) (%hi m ,nj))))
                 (setq s (+ ,(nth (+ i 10) ps) c)
                       ,(nth (+ i 10) ps) (logand s +limb-mask+)
                       ,(nth (+ i 11) ps) (+ ,(nth (+ i 11) ps) (ash s -26)))))
           ;; D = result - n with a signed borrow; keep the result iff D < 0
           (setq c 0)
           ,@(loop for k below 10
                   collect (if (< k 9)
                               `(setq ,(nth k ds) (+ (- ,(nth k rs) ,(nth k nl)) c)
                                      c (ash ,(nth k ds) -26)
                                      ,(nth k ds) (logand ,(nth k ds) +limb-mask+))
                               `(setq ,(nth k ds) (+ (- ,(nth k rs) ,(nth k nl)) c))))
           (setq mask (ash ,(nth 9 ds) -62))    ; all-ones iff result < n
           (%store ,out
                   ,@(loop for k below 10
                           collect `(logxor ,(nth k ds) (logand mask (logxor ,(nth k rs) ,(nth k ds)))))))))))

(defun nmul! (out a b)
  "OUT = A*B*2^-260 mod n (Montgomery product), canonical."
  (declare (type (simple-array t (10)) out a b))
  (%nmul-body out a b))

(defun nsqr! (out a) (nmul! out a a))

;;; --- scalar recoding ------------------------------------------------------
;;; NAF / wNAF of a sub-scalar K < 2^128 (verification only: public data, so
;;; variable time is fine), with K as five 26-bit fixnum limbs.
(defun %k-limbs (k)
  (let ((v (make-array 5)))
    (dotimes (i 5 v) (setf (svref v i) (ldb (byte 26 (* 26 i)) k)))))

(defun %k-add (v d)
  "V += D for a small (possibly negative) fixnum D, carries and borrows rippled."
  (setf (svref v 0) (+ (svref v 0) d))
  (loop for i below 4
        for x = (svref v i)
        do (cond ((minusp x) (setf (svref v i) (+ x (ash 1 26)) (svref v (1+ i)) (1- (svref v (1+ i)))))
                 ((> x +limb-mask+) (setf (svref v i) (logand x +limb-mask+) (svref v (1+ i)) (1+ (svref v (1+ i)))))
                 (t (return)))))

(defun %k-shift1 (v)
  (dotimes (i 4) (setf (svref v i) (logior (ash (svref v i) -1) (ash (logand (svref v (1+ i)) 1) 25))))
  (setf (svref v 4) (ash (svref v 4) -1)))

(defun %k-zerop (v)
  (zerop (logior (svref v 0) (svref v 1) (svref v 2) (svref v 3) (svref v 4))))

(defun naf-into (k buf)
  "NAF of K (< 2^128) into BUF -> length."
  (let ((v (%k-limbs k)) (i 0))
    (loop until (%k-zerop v) do
      (if (logbitp 0 (svref v 0))
          (let ((z (- 2 (logand (svref v 0) 3))))
            (setf (aref buf i) z)
            (%k-add v (- z)))
          (setf (aref buf i) 0))
      (%k-shift1 v)
      (incf i))
    i))

(defun wnaf-into (k w buf)
  "Width-W NAF of K (< 2^128) into BUF -> length."
  (let ((v (%k-limbs k)) (i 0) (m (ash 1 w)) (mh (ash 1 (1- w))))
    (loop until (%k-zerop v) do
      (if (logbitp 0 (svref v 0))
          (let ((z (logand (svref v 0) (- m 1))))
            (when (>= z mh) (decf z m))
            (setf (aref buf i) z)
            (%k-add v (- z)))
          (setf (aref buf i) 0))
      (%k-shift1 v)
      (incf i))
    i))
