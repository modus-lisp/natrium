;;;; sqisign/sign.lisp — SQIsign round-3 key generation and signing, level I:
;;;; sqisign-rs 0.6.1 src/sqisign.rs (keygen, sign, the secret-key encoding)
;;;; and src/lib.rs (generate's retry loop), statement for statement; and
;;;; rand_chacha 0.3's ChaCha20Rng, the generator Scruple's HD wallet seeds.
;;;;
;;;; Public API (what the Scruple wallet port is written against):
;;;;   (sqisign-keygen-from-seed seed32)          -> (values pk-bytes sk-bytes)
;;;;       ChaCha20Rng::from_seed(seed32) + sqisign_rs::generate; 83 + 270 bytes.
;;;;   (sqisign-sign sk-bytes message &key rng)   -> 176-byte compressed signature
;;;;       SigningKey::from_bytes + sign + compress, as Scruple's sign_message
;;;;       (up to 4 attempts).  RNG defaults to the OS (natrium:random-bytes);
;;;;       pass (make-chacha20-rng seed32) to reproduce a Rust signature.

(in-package #:natrium.sqisign)

(export '(chacha20-rng make-chacha20-rng bytes-rng make-bytes-rng
          +secretkey-bytes+ sqisign-keygen sqisign-keygen-from-seed sqisign-sign sqisign-sign-full
          secret-key-to-bytes secret-key-from-bytes sqisign-secret-key))

;;; --- rand_chacha 0.3.1 ChaCha20Rng -------------------------------------------------------
;;; Key = seed, 64-bit block counter from 0, 64-bit stream id 0 (words 12-13 and
;;; 14-15): natrium's original-ChaCha20 block.  rand_core's fill_bytes consumes
;;; whole 32-bit words (fill_via_u32_chunks), dropping the tail of a partial one.

(defclass chacha20-rng ()
  ((key :initarg :key :reader %chacha-key)
   (counter :initform 0 :accessor %chacha-counter)
   (buf :initform (make-array 0 :element-type '(unsigned-byte 8)) :accessor %chacha-buf)
   (pos :initform 0 :accessor %chacha-pos))
  (:documentation "rand_chacha::ChaCha20Rng::from_seed(key) as a byte stream."))

(defun make-chacha20-rng (seed)
  (assert (= (length seed) 32) () "ChaCha20Rng seeds are 32 bytes")
  (make-instance 'chacha20-rng :key (coerce seed '(simple-array (unsigned-byte 8) (*)))))

(defmethod rng-fill ((r chacha20-rng) n)
  (let ((out (make-array n :element-type '(unsigned-byte 8))) (done 0)
        (nonce (make-array 8 :element-type '(unsigned-byte 8) :initial-element 0)))
    (loop while (< done n)
          do (when (>= (%chacha-pos r) (length (%chacha-buf r)))
               (setf (%chacha-buf r) (natrium:chacha20-original-block (%chacha-key r) (%chacha-counter r) nonce)
                     (%chacha-pos r) 0)
               (incf (%chacha-counter r)))
             (let ((take (min (- n done) (- (length (%chacha-buf r)) (%chacha-pos r)))))
               (replace out (%chacha-buf r) :start1 done :start2 (%chacha-pos r) :end2 (+ (%chacha-pos r) take))
               (incf done take)
               ;; whole words: a partial word's remaining bytes are discarded
               (incf (%chacha-pos r) (* 4 (ceiling take 4)))))
    out))

(defclass bytes-rng ()
  ((fn :initarg :fn :reader %bytes-rng-fn))
  (:documentation "An entropy source: FN of N returns N bytes (or NIL on failure)."))

(defun make-bytes-rng (fn) (make-instance 'bytes-rng :fn fn))
(defmethod rng-fill ((r bytes-rng) n) (funcall (%bytes-rng-fn r) n))

(defun os-rng () (make-bytes-rng (lambda (n) (natrium:random-bytes n))))

;;; --- parameters (sqisign.rs Params, level1) ------------------------------------------------

(defconstant +secretkey-bytes+ 270)


(defstruct (sqisign-secret-key (:constructor make-sqisign-secret-key (curve secret-ideal mat)))
  "secret_key_t: E_pk, the secret ideal (inert form), the basis change mod 2^128."
  curve secret-ideal mat)

(defun %prng-seed (entropy) (rng-fill entropy 48))

(defun %domain (seed dom) (make-shake-rng seed (map '(vector (unsigned-byte 8)) #'char-code dom)))

;;; --- keygen ----------------------------------------------------------------------------------

(defun sqisign-keygen (entropy)
  "protocols_keygen: (values public-key secret-key), or NIL on an entropy failure
   or an impossible discrete logarithm.  Draws 48 bytes from ENTROPY."
  (let* ((alg (%alg)) (act (%act))
         (seed (or (%prng-seed entropy) (return-from sqisign-keygen nil)))
         (def (%domain seed "def"))
         (key (make-split-rng (%domain seed "key") def))
         secret-ideal curve b-0-two)
    (loop
      (let ((ideal (qideal-random-given-prime-norm (%sec-degree) alg key)))
        (when ideal
          (multiple-value-bind (beta ideal2) (qideal-small-equivalent-coprime ideal (ibz-zero) alg key)
            (when beta
              (multiple-value-bind (c basis) (arbitrary-isogeny-evaluation ideal2 alg act key)
                (when c
                  (setf secret-ideal ideal2 curve c b-0-two basis)
                  (return))))))))
    (let ((f-chall (+ +lambda+ +extra-torsion+)))
      (multiple-value-bind (canonical-basis hint-pk) (ec-curve-to-basis-2f-to-hint curve f-chall 0)
        (unless canonical-basis (return-from sqisign-keygen nil))
        (let ((mat (or (change-of-basis-matrix-tate canonical-basis b-0-two curve f-chall)
                       (return-from sqisign-keygen nil))))
          (dotimes (i 2) (dotimes (j 2) (setf (aref mat i j) (ibz-mod2exp (aref mat i j) +lambda+))))
          (m2-normalize mat +lambda+)
          (let ((pk-curve (copy-ec-curve curve))
                (fp-bits (* 8 +fp-bytes+))
                (si (qideal-copy secret-ideal)))
            (setf (ec-curve-a24-normalized-p pk-curve) nil)
            (sb! (qideal-norm si) (1+ fp-bits))
            (sb! (qideal-x si) (1+ fp-bits))
            (sb! (qideal-y si) (1+ fp-bits))
            (dotimes (i 2) (dotimes (j 2) (sb! (aref mat i j) (1+ (* 8 +challenge-bytes+)))))
            (values (make-sqisign-public-key pk-curve hint-pk)
                    (make-sqisign-secret-key curve si mat))))))))

;;; --- the secret-key encoding ------------------------------------------------------------------

(defun %ibz-to-bytes (x n)
  (assert (and (ibz-positive-p x) (<= (ibz-bitsize x) (* 8 n))))
  (ibz-to-le-bytes x n))

(defun secret-key-to-bytes (sk pk)
  "secret_key_to_bytes: pk || norm || x || y || the matrix, 270 bytes."
  (let ((out (make-array +secretkey-bytes+ :element-type '(unsigned-byte 8))) (pos 0))
    (flet ((put (bytes) (replace out bytes :start1 pos) (incf pos (length bytes))))
      (put (public-key-to-bytes pk))
      (let ((i (sqisign-secret-key-secret-ideal sk)))
        (put (%ibz-to-bytes (qideal-norm i) +fp-bytes+))
        (put (%ibz-to-bytes (qideal-x i) +fp-bytes+))
        (put (%ibz-to-bytes (qideal-y i) +fp-bytes+)))
      (let ((m (sqisign-secret-key-mat sk)))
        (dotimes (i 2) (dotimes (j 2) (put (%ibz-to-bytes (aref m i j) +challenge-bytes+))))))
    (assert (= pos +secretkey-bytes+))
    out))

(defun secret-key-from-bytes (bytes)
  "(values secret-key public-key), or NIL.  The integers come back with the
   sig_ibz_from_bytes bounds (64 * ceil(n / 8) + 1), as in Rust."
  (when (= (length bytes) +secretkey-bytes+)
    (let ((pk (public-key-from-bytes (subseq bytes 0 +publickey-bytes+))))
      (when pk
        (let ((pos +publickey-bytes+))
          (flet ((next (n)
                   (prog1 (ibz-from-bits (le-bytes->integer bytes pos (+ pos n)) (* 64 (ceiling n 8)))
                     (incf pos n))))
            (let* ((norm (next +fp-bytes+)) (x (next +fp-bytes+)) (y (next +fp-bytes+))
                   (mat (m2-zero)))
              (dotimes (i 2) (dotimes (j 2) (setf (aref mat i j) (next +challenge-bytes+))))
              (values (make-sqisign-secret-key (copy-ec-curve (sqisign-public-key-curve pk))
                                               (make-qideal x y norm) mat)
                      pk))))))))

;;; --- sign ------------------------------------------------------------------------------------

(defun sqisign-sign-full (pk sk msg entropy)
  "protocols_sign: the (uncompressed) signature, or NIL where the reference
   returns 0 or on an entropy failure.  Draws 48 bytes from ENTROPY."
  (let* ((alg (%alg)) (act (%act))
         (f +two-adic-exponent+)
         (reduced-order (+ +response-bits+ +hd-extra-torsion+))
         (seed (or (%prng-seed entropy) (return-from sqisign-sign-full nil)))
         (def (%domain seed "def"))
         e-com b-com ideal-commit)
    (flet ((fail () (return-from sqisign-sign-full nil)))
      ;; the commitment
      (let* ((com (make-split-rng (%domain seed "com") def))
             (ideal (or (qideal-random-given-prime-norm (%sec-degree) alg com) (fail))))
        (multiple-value-bind (beta ideal2) (qideal-small-equivalent-coprime ideal (ibz-two) alg com)
          (unless beta (fail))
          (multiple-value-bind (c b) (arbitrary-isogeny-evaluation ideal2 alg act com)
            (unless c (fail))
            (setf e-com c b-com b ideal-commit ideal2))))
      ;; the challenge
      (let* ((chall-coeff (hash-to-challenge pk e-com msg))
             (vec (m2-eval (sqisign-secret-key-mat sk) (v2 (zset 1 2) (ibz-from-bits chall-coeff (* 64 6))))))
        (multiple-value-bind (ideal-chall-two chall-split) (kernel-dlogs-to-ideal-even vec +lambda+ alg act)
          (unless ideal-chall-two (fail))
          ;; the response and the auxiliary ideal
          (let ((res (make-split-rng (%domain seed "res") def))
                (secret-ideal (sqisign-secret-key-secret-ideal sk))
                ideal-skchall resp-quat deg-odd aux-ideal aux-split)
            (multiple-value-bind (isc rq dodd scq)
                (response-element secret-ideal ideal-chall-two chall-split ideal-commit (1- +response-bits+) alg res)
              (unless isc (fail))
              (setf ideal-skchall isc resp-quat rq deg-odd dodd)
              (unless (ibz-one-p (ibz-gcd (qideal-norm ideal-skchall) (qideal-norm ideal-commit))) (fail))
              (let* ((remain (ibz-mul-2exp (ibz-one) +response-bits+))
                     (random-aux-norm (ibz-with-bound (ibz-sub remain deg-odd) (1+ +response-bits+))))
                (multiple-value-bind (ai as) (qideal-random-given-arbitrary-odd-norm random-aux-norm scq alg res)
                  (unless ai (fail))
                  (setf aux-ideal ai aux-split (qelem-copy as)))))
            (unless (and (ibz-one-p (ibz-gcd (qideal-norm aux-ideal) (qideal-norm ideal-skchall)))
                         (ibz-one-p (ibz-gcd (qideal-norm aux-ideal) (qideal-norm secret-ideal))))
              (fail))
            (let* ((ideal-skchall-aux (qideal-intersect-o0 aux-ideal ideal-skchall aux-split))
                   (remain (ibz-mul-2exp (ibz-one) (+ +response-bits+ +hd-extra-torsion+))))
              (multiple-value-bind (codomain basis) (ideal-to-isogeny-qlapoty ideal-skchall-aux alg act def)
                (unless codomain (fail))
                (let* ((e-aux (copy-ec-curve codomain))
                       (b-aux basis)
                       (degree-resp-inv (or (ibz-invmod (qideal-norm ideal-skchall) remain) (fail)))
                       (ac (qelem-coord aux-split)))
                  (dotimes (i 2) (setf (svref ac i) (ibz-modulo (ibz-mul (svref ac i) degree-resp-inv) remain)))
                  (loop for i from 2 below 4 do (sb! (svref ac i) (ibz-get-bound remain)))
                  (let ((resp-aux-quat (qelem-mul aux-split resp-quat alg)))
                    (setf b-aux (or (endomorphism-application-even-basis b-aux e-aux resp-aux-quat f nil alg act) (fail))))
                  ;; reduce both bases to the relevant order
                  (setf b-com (ec-dbl-iter-basis b-com (- f reduced-order) e-com))
                  (setf b-aux (ec-dbl-iter-basis b-aux (- f reduced-order) e-aux))
                  ;; the (2^RESPONSE_BITS, 2^RESPONSE_BITS)-isogeny
                  (let* ((degree-resp-inv (or (ibz-invmod deg-odd remain) (fail)))
                         (e12 (make-couple-curve e-com e-aux))
                         (ker (theta-kernel-from-bases b-com b-aux))
                         (scalar (ibz-value degree-resp-inv)))
                    (setf (couple-point-p2 (theta-kernel-t1 ker))
                          (ec-mul (couple-point-p2 (theta-kernel-t1 ker)) scalar reduced-order (couple-curve-e2 e12)))
                    (setf (couple-point-p2 (theta-kernel-t2 ker))
                          (ec-mul (couple-point-p2 (theta-kernel-t2 ker)) scalar reduced-order (couple-curve-e2 e12)))
                    (let ((push (list (make-couple-point (ec-basis-p b-com) (ec-identity))
                                      (make-couple-point (ec-basis-q b-com) (ec-identity))
                                      (make-couple-point (ec-basis-pmq b-com) (ec-identity)))))
                      (multiple-value-bind (out images) (theta-chain-compute-and-eval +response-bits+ e12 ker push :both)
                        (unless out (fail))
                        (let* ((e-aux-2 (copy-ec-curve (couple-curve-e2 out)))
                               (e-chall (copy-ec-curve (couple-curve-e1 out)))
                               (b-aux-2 (make-ec-basis (couple-point-p2 (first images)) (couple-point-p2 (second images))
                                                       (couple-point-p2 (third images))))
                               (b-chall-2 (make-ec-basis (couple-point-p1 (first images)) (couple-point-p1 (second images))
                                                         (couple-point-p1 (third images)))))
                          (ec-curve-normalize e-aux-2)
                          (let ((e-aux-a (ec-curve-a e-aux-2)))
                            (multiple-value-bind (b-can-chall hint-chall) (ec-curve-to-basis-2f-to-hint e-chall f reduced-order)
                              (unless b-can-chall (fail))
                              (multiple-value-bind (b-aux-2-can hint-aux) (ec-curve-to-basis-2f-to-hint e-aux-2 f reduced-order)
                                (unless b-aux-2-can (fail))
                                (let ((m-aux (or (change-of-basis-matrix-tate-invert b-aux-2-can b-aux-2 e-aux-2 reduced-order) (fail))))
                                  (setf b-chall-2 (or (matrix-application-even-basis b-chall-2 e-chall m-aux reduced-order t) (fail)))
                                  (let ((m (or (change-of-basis-matrix-tate b-chall-2 b-can-chall e-chall reduced-order) (fail))))
                                    (m2-normalize m reduced-order)
                                    (make-sqisign-signature
                                     e-aux-a
                                     (list (ibz-value (aref m 0 0)) (ibz-value (aref m 0 1))
                                           (ibz-value (aref m 1 0)) (ibz-value (aref m 1 1)))
                                     chall-coeff hint-aux hint-chall)))))))))))))))))))

;;; --- the API ----------------------------------------------------------------------------------

(defun sqisign-keygen-from-seed (seed32)
  "ChaCha20Rng::from_seed(SEED32) + sqisign_rs::generate: (values pk-bytes sk-bytes),
   83 and 270 bytes, byte-identical to the Rust wallet's keys."
  (let ((rng (make-chacha20-rng seed32)))
    (loop
      (multiple-value-bind (pk sk) (sqisign-keygen rng)
        (when pk
          (return (values (public-key-to-bytes pk) (secret-key-to-bytes sk pk))))))))

(defconstant +max-sign-attempts+ 4)

(defun sqisign-sign (sk-bytes message &key rng)
  "Scruple's sign_message: SigningKey::from_bytes(SK-BYTES), sign MESSAGE (bytes),
   compress; the 176-byte compressed signature.  Up to 4 attempts.  RNG: an rng
   object (rng-fill) for the 48-byte seed of each attempt; default the OS."
  (let ((rng (or rng (os-rng))))
    (multiple-value-bind (sk pk) (secret-key-from-bytes sk-bytes)
      (unless sk (error "sqisign-sign: malformed secret key"))
      (dotimes (attempt +max-sign-attempts+ (error "sqisign-sign: signing failed"))
        (let ((sig (sqisign-sign-full pk sk message rng)))
          (when sig
            (let ((c (compress-signature sig)))
              (when c (return (compressed-to-bytes c))))))))))
