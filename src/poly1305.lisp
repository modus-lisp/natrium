;;;; poly1305.lisp — Poly1305 one-time authenticator (RFC 8439 2.5).
;;;;
;;;; poly1305-mac is the constant-time 26-bit-limb implementation; the big-
;;;; integer poly1305-mac-reference is its differential oracle.  Poly1305 is a
;;;; ONE-TIME MAC — never reuse a key across two messages.

(in-package #:natrium)

(defun poly1305-mac-reference (key msg)
  "Big-integer reference (the differential oracle for the limb poly1305-mac)."
  (declare (type u8v key msg))
  (let* ((r (logand (le->uint key 0 16) #x0ffffffc0ffffffc0ffffffc0fffffff)) ; clamp r
         (s (le->uint key 16 16))
         (p (- (ash 1 130) 5))
         (a 0)
         (len (length msg)))
    (loop for i from 0 below len by 16 do
      (let* ((blen (min 16 (- len i)))
             (n (logior (le->uint msg i blen) (ash 1 (* 8 blen))))) ; append the high 1 bit
        (setf a (mod (* (+ a n) r) p))))
    (uint->le (logand (+ a s) (1- (ash 1 128))) 16)))

;;; Constant-time Poly1305: the accumulator and clamped r are held in 5 limbs of
;;; 26 bits; each block does a fixed 5x5-limb multiply mod 2^130-5 (high limbs
;;; fold back with the *5 wrap) and a fixed carry chain — no data-dependent
;;; branch/index/count.  Uniform structure like fe25519; the native backend
;;; closes the instruction-level gap.  (r,s) is a one-time key per message.
;;; Every value below stays a fixnum where a fixnum is 31 bits (i386, arm32, ...): limbs come
;;; from bytes (a little-endian u32 is a bignum there), the tag goes out a byte at a time, and
;;; on :MODUS-LIMB26 the 26x26-bit limb products are taken in halves by MUL26LO / MUL26HI.

(defmacro %p26-load (b o k)
  "Bits [26K, 26K+26) of the 16 bytes of B from O (K = 0..4, a constant; limb 4 is the
24 bits 104..127), as a fixnum: three bytes shifted, and only the low bits of a fourth."
  (let* ((bit (* 26 k)) (at (ash bit -3)) (sh (logand bit 7)))
    `(logior (ash (logior (aref ,b (+ ,o ,at)) (ash (aref ,b (+ ,o ,(+ at 1))) 8)
                          (ash (aref ,b (+ ,o ,(+ at 2))) 16))
                  ,(- sh))
             ,(if (= k 4) 0
                  `(ash (logand (aref ,b (+ ,o ,(+ at 3))) ,(1- (ash 1 (+ 2 sh)))) ,(- 24 sh))))))

#+(and modus-limb26 (not modus))
(progn                                  ; the intrinsics, for testing this path on a host Lisp
  (declaim (inline mul26lo mul26hi))
  (defun mul26lo (a b) (logand (* a b) #x3FFFFFF))
  (defun mul26hi (a b) (ash (* a b) -26)))

(defmacro %p26-mul (h0 h1 h2 h3 h4 r0 r1 r2 r3 r4 s1 s2 s3 s4)
  "H = H*R mod 2^130-5 in place, five 26-bit limbs; S_i = 5 R_i."
  #-modus-limb26
  `(let ((d0 (+ (* ,h0 ,r0) (* ,h1 ,s4) (* ,h2 ,s3) (* ,h3 ,s2) (* ,h4 ,s1)))
         (d1 (+ (* ,h0 ,r1) (* ,h1 ,r0) (* ,h2 ,s4) (* ,h3 ,s3) (* ,h4 ,s2)))
         (d2 (+ (* ,h0 ,r2) (* ,h1 ,r1) (* ,h2 ,r0) (* ,h3 ,s4) (* ,h4 ,s3)))
         (d3 (+ (* ,h0 ,r3) (* ,h1 ,r2) (* ,h2 ,r1) (* ,h3 ,r0) (* ,h4 ,s4)))
         (d4 (+ (* ,h0 ,r4) (* ,h1 ,r3) (* ,h2 ,r2) (* ,h3 ,r1) (* ,h4 ,r0))))
     (%p26-carry ,h0 ,h1 ,h2 ,h3 ,h4 d0 d1 d2 d3 d4))
  ;; 31-bit fixnums: the nine product columns of H*R, each limb product split at 26 bits
  ;; (H_i < 2^27, R_j < 2^26: a low half < 2^26, a high half < 2^27, so a column of five
  ;; sums below 10*2^26 < 2^30), carried into ten 26-bit limbs P_0..P_9; 2^130 = 5 mod p
  ;; folds P_(k+5) into limb k as 5*P (< 2^29).
  #+modus-limb26
  (let* ((hs (list h0 h1 h2 h3 h4)) (rs (list r0 r1 r2 r3 r4))
         (ls (loop for k below 9 collect (gensym "L"))) (his (loop for k below 9 collect (gensym "H")))
         (ps (loop for k below 10 collect (gensym "P"))))
    (declare (ignorable s1 s2 s3 s4))
    `(let (,@(loop for k below 9
                   for pairs = (loop for i from (max 0 (- k 4)) to (min k 4) collect (list (nth i hs) (nth (- k i) rs)))
                   collect `(,(nth k ls) (+ ,@(loop for (a b) in pairs collect `(mul26lo ,a ,b))))
                   collect `(,(nth k his) (+ ,@(loop for (a b) in pairs collect `(mul26hi ,a ,b)))))
           (c 0) (u 0) ,@(loop for p in ps collect `(,p 0)))
       ,@(loop for k below 10
               collect `(setq u (+ ,(if (< k 9) (nth k ls) 0) c)
                              c (ash u -26)
                              u (+ (logand u #x3ffffff) ,(if (> k 0) (nth (1- k) his) 0))
                              c (+ c (ash u -26))
                              ,(nth k ps) (logand u #x3ffffff)))
       (let ,(loop for k below 5 for d in '(d0 d1 d2 d3 d4)
                   collect `(,d (+ ,(nth k ps) (* 5 ,(nth (+ k 5) ps)))))
         (%p26-carry ,h0 ,h1 ,h2 ,h3 ,h4 d0 d1 d2 d3 d4)))))

(defmacro %p26-carry (h0 h1 h2 h3 h4 d0 d1 d2 d3 d4)
  "Carry the column sums D into the limbs H, folding 2^130 = 5."
  `(let ((c 0))
     (setf c (ash ,d0 -26) ,h0 (logand ,d0 #x3ffffff)) (incf ,d1 c)
     (setf c (ash ,d1 -26) ,h1 (logand ,d1 #x3ffffff)) (incf ,d2 c)
     (setf c (ash ,d2 -26) ,h2 (logand ,d2 #x3ffffff)) (incf ,d3 c)
     (setf c (ash ,d3 -26) ,h3 (logand ,d3 #x3ffffff)) (incf ,d4 c)
     (setf c (ash ,d4 -26) ,h4 (logand ,d4 #x3ffffff)) (incf ,h0 (* 5 c))
     (setf c (ash ,h0 -26) ,h0 (logand ,h0 #x3ffffff)) (incf ,h1 c)))

(defun poly1305-mac (key msg &key (end (length msg)))
  "Poly1305 tag of MSG (its first END bytes) under the 32-byte one-time KEY -> fresh 16-byte tag."
  (declare (type u8v key msg))
  (let* ((m26 #x3ffffff)
         ;; Clamped r as five 26-bit limbs straight from the key bytes (donna):
         ;; the masks are the RFC 8439 clamp applied limb by limb.
         (r0 (logand (%p26-load key 0 0) #x3ffffff))
         (r1 (logand (%p26-load key 0 1) #x3ffff03))
         (r2 (logand (%p26-load key 0 2) #x3ffc0ff))
         (r3 (logand (%p26-load key 0 3) #x3f03fff))
         (r4 (logand (%p26-load key 0 4) #x00fffff))
         (s1 (* 5 r1)) (s2 (* 5 r2)) (s3 (* 5 r3)) (s4 (* 5 r4))
         (h0 0) (h1 0) (h2 0) (h3 0) (h4 0)
         (pad (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0))
         (len end))
    (declare (ignorable s1 s2 s3 s4))
    (loop for i from 0 below len by 16 do
      ;; Limbs straight from the bytes (poly1305-donna).  Decoding the block into
      ;; one 128-bit integer first made every block a bignum (plus a 2^128 pad
      ;; bit), which dominated the MAC on any Lisp whose bignums are slow.  A
      ;; short final block is copied into a zeroed 16-byte buffer with the RFC
      ;; 8439 0x01 pad byte after it, and then carries no 2^128 bit, exactly as
      ;; donna does.
      (let* ((blen (min 16 (- len i)))
             (b (if (= blen 16) msg pad))
             (o (if (= blen 16) i 0))
             (hibit (if (= blen 16) #x1000000 0)))
        (when (< blen 16)
          (fill pad 0)
          (replace pad msg :start2 i :end2 (+ i blen))
          (setf (aref pad blen) 1))
        (incf h0 (%p26-load b o 0))
        (incf h1 (%p26-load b o 1))
        (incf h2 (%p26-load b o 2))
        (incf h3 (%p26-load b o 3))
        (incf h4 (logior (%p26-load b o 4) hibit))
        (%p26-mul h0 h1 h2 h3 h4 r0 r1 r2 r3 r4 s1 s2 s3 s4)))
    ;; Finalize (donna), all in fixnum limbs: carry fully, reduce mod 2^130-5
    ;; by computing h - p and choosing it with a mask (no branch on the
    ;; secret accumulator), add s mod 2^128, write little-endian.
    (let ((c 0))
      (setf c (ash h1 -26) h1 (logand h1 m26)) (incf h2 c)
      (setf c (ash h2 -26) h2 (logand h2 m26)) (incf h3 c)
      (setf c (ash h3 -26) h3 (logand h3 m26)) (incf h4 c)
      (setf c (ash h4 -26) h4 (logand h4 m26)) (incf h0 (* 5 c))
      (setf c (ash h0 -26) h0 (logand h0 m26)) (incf h1 c)
      (let* ((g0 (+ h0 5))         (c0 (ash g0 -26)) (g0 (logand g0 m26))
             (g1 (+ h1 c0))        (c1 (ash g1 -26)) (g1 (logand g1 m26))
             (g2 (+ h2 c1))        (c2 (ash g2 -26)) (g2 (logand g2 m26))
             (g3 (+ h3 c2))        (c3 (ash g3 -26)) (g3 (logand g3 m26))
             (g4 (- (+ h4 c3) (ash 1 26)))
             ;; -1 when h < p (keep h), 0 when h >= p (take g = h - p).
             (keep (ash g4 -30))
             (take (lognot keep)))
        (flet ((pick (h g) (logior (logand h keep) (logand g take))))
          (setf h0 (pick h0 g0) h1 (pick h1 g1) h2 (pick h2 g2)
                h3 (pick h3 g3) h4 (pick h4 (logand g4 m26)))))
      ;; tag = (h + s) mod 2^128, a byte at a time: each limb goes in as 13 bits and 13 bits,
      ;; so ACC (< 2^8 between) stays < 2^21 and the byte sum < 2^9
      (let ((out (make-u8v 16)) (acc 0) (bits 0) (o 0) (carry 0))
        (flet ((put (v n)
                 (setf acc (logior acc (ash v bits)) bits (+ bits n))
                 (loop while (and (>= bits 8) (< o 16))
                       do (let ((x (+ (logand acc #xff) (aref key (+ 16 o)) carry)))
                            (setf (aref out o) (logand x #xff) carry (ash x -8)
                                  acc (ash acc -8) bits (- bits 8) o (1+ o))))))
          (dolist (l (list h0 h1 h2 h3 h4))
            (put (logand l #x1fff) 13)
            (put (ash l -13) 13)))
        out))))

(defun poly1305-key-gen (key nonce)
  "RFC 8439 2.6: derive a Poly1305 one-time key = first 32 bytes of the ChaCha20
   keystream block at counter 0.  KEY 32 bytes, NONCE 12 bytes."
  (subseq (chacha20-block key 0 nonce) 0 32))
