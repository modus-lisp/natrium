;;;; SQIsign round-3 verification, level I: key and signature encodings, the
;;;; challenge hash, verify, and the 176-byte compressed signatures Scruple
;;;; uses. Transcribed from sqisign-verify 0.6.1 src/sqisign.rs and
;;;; src/compressed.rs. Scalars are non-negative integers.

(in-package #:natrium.sqisign)

(export '(+lambda+ +response-bits+ +response-bytes+ +challenge-bytes+
          +publickey-bytes+ +signature-bytes+ +compressed-bytes+ +hd-extra-torsion+
          sqisign-public-key sqisign-public-key-curve sqisign-public-key-hint
          make-sqisign-public-key public-key-from-bytes public-key-to-bytes
          sqisign-signature make-sqisign-signature sqisign-signature-e-aux-a sqisign-signature-mat
          sqisign-signature-chall-coeff sqisign-signature-hint-aux sqisign-signature-hint-chall
          signature-from-bytes signature-to-bytes hash-to-challenge
          prepare-public-key sqisign-verify
          compressed-signature compress-signature compressed-from-bytes compressed-to-bytes
          sqisign-verify-compressed decompress-signature))

;;; Level I parameters (params/sqisign_v3.rs p324_3)

(defconstant +lambda+ 128)
(defconstant +response-bits+ 196)
(defconstant +response-bytes+ 25)
(defconstant +challenge-bytes+ 16)
(defconstant +publickey-bytes+ 83)
(defconstant +signature-bytes+ 200)
(defconstant +hd-extra-torsion+ 2)
(defconstant +entry-bytes+ (ceiling +response-bits+ 8))
(defconstant +compressed-bytes+ (+ (* 2 +fp-bytes+) (* 3 +entry-bytes+) +challenge-bytes+ 3))

(defun %digits-from-bytes (bytes start n) (le-bytes->integer bytes start (+ start n)))

;;; Public keys and signatures

(defstruct (sqisign-public-key (:constructor make-sqisign-public-key (curve hint))) curve hint)

(defstruct (sqisign-signature (:constructor make-sqisign-signature (e-aux-a mat chall-coeff hint-aux hint-chall)))
  e-aux-a
  mat            ; (m00 m01 m10 m11), the basis-change matrix row by row
  chall-coeff hint-aux hint-chall)

(defun public-key-from-bytes (bytes)
  "Decode A_pk || hint (A canonical), or NIL."
  (when (= (length bytes) +publickey-bytes+)
    (let ((a (fp2-decode (subseq bytes 0 (* 2 +fp-bytes+)))))
      (when a
        (make-sqisign-public-key (make-ec-curve :a a) (aref bytes (* 2 +fp-bytes+)))))))

(defun public-key-to-bytes (pk)
  (let* ((e (sqisign-public-key-curve pk))
         (out (make-array +publickey-bytes+ :element-type '(unsigned-byte 8))))
    (replace out (fp2-encode (fp2-mul (ec-curve-a e) (fp2-inv (ec-curve-c e)))))
    (setf (aref out (* 2 +fp-bytes+)) (sqisign-public-key-hint pk))
    out))

(defun signature-from-bytes (bytes)
  "Decode the 200-byte uncompressed signature (A_aux canonical), or NIL."
  (when (= (length bytes) +signature-bytes+)
    (let* ((pos (* 2 +fp-bytes+))
           (a (fp2-decode (subseq bytes 0 pos))))
      (when a
        (flet ((next (n) (prog1 (%digits-from-bytes bytes pos n) (incf pos n))))
          (let* ((mat (loop repeat 4 collect (next +response-bytes+)))
                 (chall (next +challenge-bytes+)))
            (make-sqisign-signature a mat chall (aref bytes pos) (aref bytes (1+ pos)))))))))

(defun signature-to-bytes (sig)
  (let ((out (make-array +signature-bytes+ :element-type '(unsigned-byte 8)))
        (pos (* 2 +fp-bytes+)))
    (replace out (fp2-encode (sqisign-signature-e-aux-a sig)))
    (flet ((put (x n) (replace out (integer->le-bytes (ldb (byte (* 8 n) 0) x) n) :start1 pos) (incf pos n)))
      (dolist (x (sqisign-signature-mat sig)) (put x +response-bytes+))
      (put (sqisign-signature-chall-coeff sig) +challenge-bytes+))
    (setf (aref out pos) (sqisign-signature-hint-aux sig)
          (aref out (1+ pos)) (sqisign-signature-hint-chall sig))
    out))

(defun hash-to-challenge (pk com-curve msg)
  "SHAKE256(\"SQI\" || pk || A_com || msg), first 16 bytes as a little-endian integer."
  (let ((st (natrium:make-shake256-state)))
    (natrium:sha3-update st (map '(vector (unsigned-byte 8)) #'char-code "SQI"))
    (natrium:sha3-update st (public-key-to-bytes pk))
    (natrium:sha3-update st (fp2-encode (ec-curve-a com-curve)))
    (natrium:sha3-update st msg)
    (le-bytes->integer (natrium:sha3-final st +challenge-bytes+))))

(defun %check-canonical-basis-change-matrix (mat)
  (let ((mid-bits (+ +response-bits+ +hd-extra-torsion+ -1))
        (normal nil))
    (dolist (x mat t)
      (let ((bits (integer-length x)))
        (when (> bits (1+ mid-bits)) (return nil))
        (unless normal
          (when (and (= bits (1+ mid-bits)) (/= x (ash 1 mid-bits))) (return nil))
          (setf normal (and (<= bits mid-bits) (/= bits 0))))))))

;;; Verification

(defstruct (%prepared-key (:conc-name %pk-)) pk curve basis)

(defun prepare-public-key (pk)
  "The per-key work (canonical basis of E_pk[2^(lambda+2)]), or NIL."
  (let ((a (ec-curve-a (sqisign-public-key-curve pk))))
    (when (ec-curve-verify-a a)
      (let* ((curve (copy-ec-curve (sqisign-public-key-curve pk)))
             (basis (ec-curve-to-basis-2f-from-hint curve (+ +lambda+ +extra-torsion+)
                                                    (sqisign-public-key-hint pk))))
        (when basis (make-%prepared-key :pk pk :curve curve :basis basis))))))

(defun %challenge-state (key e-aux-a chall-coeff hint-chall hint-aux)
  "(values e-chall b-chall-can e-aux b-aux-can) or NIL."
  (let ((e-aux (ec-curve-from-a e-aux-a)))
    (when e-aux
      (let* ((e-pk (copy-ec-curve (%pk-curve key)))
             (b (%pk-basis key))
             (kernel (ec-ladder3pt chall-coeff 6 (ec-basis-p b) (ec-basis-q b) (ec-basis-pmq b) e-pk))
             (e-chall (and kernel (iso-isogeny-2chain-from e-pk kernel (+ +lambda+ +extra-torsion+)))))
        (when e-chall
          (let* ((reduced-order (+ +response-bits+ +hd-extra-torsion+))
                 (b-chall (ec-curve-to-basis-2f-from-hint e-chall reduced-order hint-chall))
                 (b-aux (and b-chall (ec-curve-to-basis-2f-from-hint e-aux reduced-order hint-aux))))
            (when b-aux (values e-chall b-chall e-aux b-aux))))))))

(defun %finish (key e-chall b-chall-can e-aux b-aux-can mat chall-coeff msg)
  (destructuring-bind (m00 m01 m10 m11) mat
    (let* ((reduced-order (+ +response-bits+ +hd-extra-torsion+))
           (p (ec-biscalar-mul-verif m00 m10 reduced-order b-chall-can e-chall))
           (q (and p (ec-biscalar-mul-verif m01 m11 reduced-order b-chall-can e-chall))))
      (when q
        (let ((cod (theta-chain-compute-and-eval
                    +response-bits+ (make-couple-curve e-chall e-aux)
                    (theta-kernel-from-bases (make-ec-basis p q (ec-basis-pmq b-chall-can)) b-aux-can)
                    '() :verify)))
          (and cod (= (hash-to-challenge (%pk-pk key) (couple-curve-e1 cod) msg) chall-coeff)))))))

(defun %verify-inner (key sig msg)
  (and (%check-canonical-basis-change-matrix (sqisign-signature-mat sig))
       (multiple-value-bind (e-chall b-chall e-aux b-aux)
           (%challenge-state key (sqisign-signature-e-aux-a sig) (sqisign-signature-chall-coeff sig)
                             (sqisign-signature-hint-chall sig) (sqisign-signature-hint-aux sig))
         (and e-chall
              (%finish key e-chall b-chall e-aux b-aux (sqisign-signature-mat sig)
                       (sqisign-signature-chall-coeff sig) msg)))))

(defun %as-key (pk) (if (%prepared-key-p pk) pk (prepare-public-key pk)))

(defun sqisign-verify (pk sig msg)
  "True if SIG (a sqisign-signature) is valid for MSG (octets) under PK (a public
key or a prepared one)."
  (let ((key (%as-key pk)))
    (and key (%verify-inner key sig msg) t)))

;;; Compressed signatures (compressed.rs)

(defstruct (compressed-signature (:conc-name %cs-)) e-aux-a m00 m01 m-var chall-coeff bits hint-aux hint-chall)

(defun %mask (x tt) (ldb (byte tt 0) x))

(defun compress-signature (sig)
  "The compressed form, or NIL if the matrix determinant is even."
  (destructuring-bind (m00 m01 m10 m11) (sqisign-signature-mat sig)
    (let ((r +response-bits+))
      (when (oddp (logxor (logand m00 m11) (logand m01 m10)))
        (make-compressed-signature
         :e-aux-a (sqisign-signature-e-aux-a sig)
         :m00 (%mask m00 r) :m01 (%mask m01 r)
         :m-var (%mask (if (oddp m00) m10 m11) r)
         :chall-coeff (sqisign-signature-chall-coeff sig)
         :bits (logior (ldb (byte 1 r) m00) (ash (ldb (byte 1 r) m01) 1)
                       (ash (ldb (byte 1 r) m10) 2) (ash (ldb (byte 1 r) m11) 3))
         :hint-aux (sqisign-signature-hint-aux sig)
         :hint-chall (sqisign-signature-hint-chall sig))))))

(defun %inv-mod-2exp (a tt)
  (when (oddp a)
    (let ((x (%mask a tt)) (bits 3) (m (ash 1 tt)))
      (loop while (< bits tt)
            do (setf x (mod (* x (mod (- 2 (* a x)) m)) m)
                     bits (* bits 2)))
      x)))

(defun %reconstruct (c det)
  (let* ((r +response-bits+) (m (ash 1 r))
         (m00 (%cs-m00 c)) (m01 (%cs-m01 c)) (mv (%cs-m-var c))
         m10 m11)
    (if (oddp m00)
        (let ((inv (%inv-mod-2exp m00 r)))
          (unless inv (return-from %reconstruct nil))
          (setf m10 mv m11 (mod (* (mod (+ det (* m01 mv)) m) inv) m)))
        (let ((inv (%inv-mod-2exp m01 r)))
          (unless inv (return-from %reconstruct nil))
          (setf m10 (mod (* (mod (- (* m00 mv) det) m) inv) m) m11 mv)))
    (let ((bits (%cs-bits c)))
      (list (logior m00 (ash (ldb (byte 1 0) bits) r))
            (logior m01 (ash (ldb (byte 1 1) bits) r))
            (logior m10 (ash (ldb (byte 1 2) bits) r))
            (logior m11 (ash (ldb (byte 1 3) bits) r))))))

(defun compressed-to-bytes (c)
  (let ((out (make-array +compressed-bytes+ :element-type '(unsigned-byte 8)))
        (pos (* 2 +fp-bytes+)))
    (replace out (fp2-encode (%cs-e-aux-a c)))
    (flet ((put (x n) (replace out (integer->le-bytes (ldb (byte (* 8 n) 0) x) n) :start1 pos) (incf pos n)))
      (put (%cs-m00 c) +entry-bytes+)
      (put (%cs-m01 c) +entry-bytes+)
      (put (%cs-m-var c) +entry-bytes+)
      (put (%cs-chall-coeff c) +challenge-bytes+))
    (setf (aref out pos) (logand (%cs-bits c) #x0f)
          (aref out (+ pos 1)) (%cs-hint-aux c)
          (aref out (+ pos 2)) (%cs-hint-chall c))
    out))

(defun compressed-from-bytes (bytes)
  "Strict decode of the 176-byte compressed signature, or NIL."
  (when (= (length bytes) +compressed-bytes+)
    (let* ((pos (* 2 +fp-bytes+))
           (a (fp2-decode (subseq bytes 0 pos))))
      (when a
        (flet ((next (n) (prog1 (%digits-from-bytes bytes pos n) (incf pos n))))
          (let* ((m00 (next +entry-bytes+)) (m01 (next +entry-bytes+)) (mv (next +entry-bytes+))
                 (chall (next +challenge-bytes+))
                 (r +response-bits+))
            (when (and (every (lambda (x) (= x (%mask x r))) (list m00 m01 mv))
                       (or (oddp m00) (oddp m01))
                       (zerop (logand (aref bytes pos) (lognot #x0f))))
              (make-compressed-signature :e-aux-a a :m00 m00 :m01 m01 :m-var mv :chall-coeff chall
                                         :bits (aref bytes pos) :hint-aux (aref bytes (+ pos 1))
                                         :hint-chall (aref bytes (+ pos 2))))))))))

(defun %pairing-dlog (e-chall b-chall e-aux b-aux)
  (let* ((tt (+ +response-bits+ +hd-extra-torsion+))
         (g (weil tt (ec-basis-p b-chall) (ec-basis-q b-chall) (ec-basis-pmq b-chall) (copy-ec-curve e-chall)))
         (h (weil tt (ec-basis-p b-aux) (ec-basis-q b-aux) (ec-basis-pmq b-aux) (copy-ec-curve e-aux))))
    (fp2-dlog-2e (fp2-inv h) (fp2-inv g) tt)))

(defun %recover (key c)
  "(values signature e-chall b-chall e-aux b-aux) or NIL."
  (multiple-value-bind (e-chall b-chall e-aux b-aux)
      (%challenge-state key (%cs-e-aux-a c) (%cs-chall-coeff c) (%cs-hint-chall c) (%cs-hint-aux c))
    (when e-chall
      (let* ((y (%pairing-dlog e-chall b-chall e-aux b-aux))
             (mat (and y (%reconstruct c (%mask y +response-bits+)))))
        (when (and mat (%check-canonical-basis-change-matrix mat))
          (values (make-sqisign-signature (%cs-e-aux-a c) mat (%cs-chall-coeff c)
                                          (%cs-hint-aux c) (%cs-hint-chall c))
                  e-chall b-chall e-aux b-aux))))))

(defun sqisign-verify-compressed (pk c msg)
  "True if the compressed signature C is valid for MSG under PK (public or prepared key)."
  (let ((key (%as-key pk)))
    (when key
      (multiple-value-bind (sig e-chall b-chall e-aux b-aux) (%recover key c)
        (and sig
             (%finish key e-chall b-chall e-aux b-aux (sqisign-signature-mat sig)
                      (sqisign-signature-chall-coeff sig) msg)
             t)))))

(defun decompress-signature (pk c)
  "The standard signature C stands for under PK, or NIL."
  (let ((key (%as-key pk)))
    (and key (values (%recover key c)))))
