;;;; argon2.lisp — Argon2 (RFC 9106): Argon2d, Argon2i and Argon2id, versions 0x13
;;;; and 0x10, with any lane count, an optional secret K and associated data X.
;;;; Pure Common Lisp on BLAKE2b (blake2b.lisp).  Follows the reference
;;;; implementation's fill order (lanes run one after another inside each slice,
;;;; which gives the same memory as running them in parallel).
;;;;
;;;; The memory is ordinary heap: (unsigned-byte 64) words, which SBCL keeps
;;;; unboxed.  Argon2 is memory-hard by design, so the memory holds password-
;;;; derived data; it is zeroed before ARGON2 returns, but a copying collector may
;;;; have left earlier copies of small buffers (H0, the seed blocks) behind.

(in-package #:natrium)

(defconstant +argon2-block-words+ 128)
(defconstant +argon2-sync-points+ 4)
(defconstant +argon2-addresses-per-block+ 128)

(defun %le32-bytes (x)
  (let ((v (make-u8v 4)))
    (dotimes (i 4 v) (setf (aref v i) (ldb (byte 8 (* 8 i)) x)))))

(defun argon2-blake2b-long (out-len &rest parts)
  "Argon2's variable-length hash H'^OUT-LEN over the concatenation of PARTS."
  (let ((st (make-blake2b-state :size (min out-len 64))))
    (blake2b-update st (%le32-bytes out-len))
    (dolist (p parts) (blake2b-update st p))
    (if (<= out-len 64)
        (blake2b-final st)
        (let ((out (make-u8v out-len))
              (v (blake2b-final (let ((s (make-blake2b-state :size 64)))
                                  (blake2b-update s (%le32-bytes out-len))
                                  (dolist (p parts) (blake2b-update s p))
                                  s)))
              (pos 0))
          (loop while (> (- out-len pos) 64)
                do (replace out v :start1 pos :end2 32)
                   (incf pos 32)
                   (when (> (- out-len pos) 64)
                     (setf v (blake2b v :size 64))))
          (replace out (blake2b v :size (- out-len pos)) :start1 pos)
          out))))

(defmacro %blamka (x y)
  `(ldb (byte 64 0) (+ ,x ,y (ldb (byte 64 0) (* 2 (ldb (byte 32 0) ,x) (ldb (byte 32 0) ,y))))))

(defmacro %argon2-round (&rest v)
  "The BLAKE2b round without a message and with BlaMka's G, over 16 variables."
  (flet ((g (a b c d)
           `(setf ,a (%blamka ,a ,b) ,d (%ror64 (logxor ,d ,a) 32)
                  ,c (%blamka ,c ,d) ,b (%ror64 (logxor ,b ,c) 24)
                  ,a (%blamka ,a ,b) ,d (%ror64 (logxor ,d ,a) 16)
                  ,c (%blamka ,c ,d) ,b (%ror64 (logxor ,b ,c) 63))))
    (destructuring-bind (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) v
      `(progn ,(g v0 v4 v8 v12) ,(g v1 v5 v9 v13) ,(g v2 v6 v10 v14) ,(g v3 v7 v11 v15)
              ,(g v0 v5 v10 v15) ,(g v1 v6 v11 v12) ,(g v2 v7 v8 v13) ,(g v3 v4 v9 v14)))))

(defmacro %argon2-permute (z indices)
  (let ((vars (loop repeat 16 collect (gensym "V")))
        (idx (loop repeat 16 collect (gensym "I"))))
    `(let* (,@(mapcar #'list idx indices)
            ,@(mapcar (lambda (v i) `(,v (aref ,z ,i))) vars idx))
       (declare (type u64 ,@vars) (type fixnum ,@idx))
       (%argon2-round ,@vars)
       ,@(mapcar (lambda (v i) `(setf (aref ,z ,i) ,v)) vars idx))))

(deftype %argon2-words () '(simple-array u64 (*)))

(defun %argon2-fill-block (xm x ym y nm next with-xor r z)
  "NM[NEXT..] = G(XM[X..], YM[Y..]), xored into the old block when WITH-XOR.  All
offsets are word offsets; R and Z are 128-word scratch."
  (declare (type %argon2-words xm ym nm r z) (type fixnum x y next)
           (optimize speed (safety 0)))
  (dotimes (i 128)
    (let ((w (logxor (aref xm (+ x i)) (aref ym (+ y i)))))
      (setf (aref r i) w (aref z i) w)))
  (dotimes (i 8)
    (let ((b (* 16 i)))
      (declare (type fixnum b))
      (%argon2-permute z #.(loop for k below 16 collect `(+ b ,k)))))
  (dotimes (i 8)
    (let ((b (* 2 i)))
      (declare (type fixnum b))
      (%argon2-permute z #.(loop for k below 8 append `((+ b ,(* 16 k)) (+ b ,(1+ (* 16 k))))))))
  (if with-xor
      (dotimes (i 128)
        (setf (aref nm (+ next i)) (logxor (aref nm (+ next i)) (aref z i) (aref r i))))
      (dotimes (i 128)
        (setf (aref nm (+ next i)) (logxor (aref z i) (aref r i))))))

(defun %argon2-type-code (type)
  (ecase type (:argon2d 0) (:argon2i 1) (:argon2id 2)))

(defun %bytes-or-empty (x) (if x (coerce x 'u8v) (make-u8v 0)))

(defun argon2 (type password salt &key (memory 19456) (iterations 2) (parallelism 1)
                                      (tag-length 32) secret ad (version #x13))
  "Argon2 TYPE (:argon2d, :argon2i or :argon2id) of PASSWORD with SALT (bytes):
MEMORY KiB, ITERATIONS passes, PARALLELISM lanes, a TAG-LENGTH-byte tag.  SECRET
(K) and AD (X) are optional byte vectors; VERSION is #x13 (default) or #x10.  The
defaults are OWASP's minimum (19 MiB, 2 passes, 1 lane)."
  (let ((password (%bytes-or-empty password)) (salt (%bytes-or-empty salt))
        (secret (%bytes-or-empty secret)) (ad (%bytes-or-empty ad))
        (type-code (%argon2-type-code type)))
    (unless (member version '(#x10 #x13)) (error "unsupported Argon2 version #x~x" version))
    (unless (<= 1 parallelism #xffffff) (error "Argon2 parallelism ~d out of range 1..2^24-1" parallelism))
    (unless (<= 4 tag-length #xffffffff) (error "Argon2 tag length ~d out of range 4..2^32-1" tag-length))
    (unless (<= 1 iterations #xffffffff) (error "Argon2 iterations ~d out of range 1..2^32-1" iterations))
    (unless (<= (* 8 parallelism) memory #xffffffff)
      (error "Argon2 memory ~d KiB out of range ~d..2^32-1 for ~d lanes" memory (* 8 parallelism) parallelism))
    (unless (>= (length salt) 8) (error "Argon2 salt must be at least 8 bytes, got ~d" (length salt)))
    (let* ((p parallelism)
           (blocks (* 4 p (floor memory (* 4 p))))      ; m'
           (lane-length (floor blocks p))               ; q
           (segment-length (floor lane-length +argon2-sync-points+))
           (h0 (blake2b (u8cat (%le32-bytes p) (%le32-bytes tag-length) (%le32-bytes memory)
                               (%le32-bytes iterations) (%le32-bytes version) (%le32-bytes type-code)
                               (%le32-bytes (length password)) password
                               (%le32-bytes (length salt)) salt
                               (%le32-bytes (length secret)) secret
                               (%le32-bytes (length ad)) ad)
                        :size 64))
           (mem (make-array (* blocks 128) :element-type 'u64 :initial-element 0))
           (r (make-array 128 :element-type 'u64))
           (z (make-array 128 :element-type 'u64))
           (zero (make-array 128 :element-type 'u64 :initial-element 0))
           (input (make-array 128 :element-type 'u64 :initial-element 0))
           (address (make-array 128 :element-type 'u64 :initial-element 0)))
      (declare (type %argon2-words mem))
      (flet ((block-offset (lane index) (* 128 (+ (* lane lane-length) index)))
             (load-block (offset bytes)
               (dotimes (i 128)
                 (let ((w 0))
                   (loop for k from 7 downto 0
                         do (setf w (logior (ash w 8) (aref bytes (+ (* 8 i) k)))))
                   (setf (aref mem (+ offset i)) w)))))
        ;; the first two blocks of every lane
        (dotimes (lane p)
          (dotimes (b 2)
            (load-block (block-offset lane b)
                        (argon2-blake2b-long 1024 h0 (%le32-bytes b) (%le32-bytes lane)))))
        (dotimes (pass iterations)
          (dotimes (slice +argon2-sync-points+)
            (dotimes (lane p)
              (let* ((independent (or (= type-code 1)
                                      (and (= type-code 2) (zerop pass)
                                           (< slice (floor +argon2-sync-points+ 2)))))
                     (start (if (and (zerop pass) (zerop slice)) 2 0))
                     (curr (+ (* lane lane-length) (* slice segment-length) start))
                     (prev (if (zerop (mod curr lane-length))
                               (+ curr lane-length -1)
                               (1- curr))))
                (declare (type fixnum start curr prev))
                (when independent
                  (fill input 0)
                  (setf (aref input 0) pass (aref input 1) lane (aref input 2) slice
                        (aref input 3) blocks (aref input 4) iterations (aref input 5) type-code))
                (flet ((next-addresses ()
                         (incf (aref input 6))
                         (%argon2-fill-block zero 0 input 0 address 0 nil r z)
                         (%argon2-fill-block zero 0 address 0 address 0 nil r z)))
                  (when (and independent (zerop pass) (zerop slice))
                    (next-addresses))
                  (loop for index of-type fixnum from start below segment-length
                        do (let* ((pseudo-rand
                                    (if independent
                                        (progn
                                          (when (zerop (mod index +argon2-addresses-per-block+))
                                            (next-addresses))
                                          (aref address (mod index +argon2-addresses-per-block+)))
                                        (aref mem (* 128 prev))))
                                  (ref-lane (if (and (zerop pass) (zerop slice))
                                                lane
                                                (mod (ash pseudo-rand -32) p)))
                                  (same-lane (= ref-lane lane))
                                  (area (if (zerop pass)
                                            (if (zerop slice)
                                                (1- index)
                                                (if same-lane
                                                    (+ (* slice segment-length) index -1)
                                                    (+ (* slice segment-length) (if (zerop index) -1 0))))
                                            (if same-lane
                                                (+ (- lane-length segment-length) index -1)
                                                (+ (- lane-length segment-length) (if (zerop index) -1 0)))))
                                  (j1 (ldb (byte 32 0) pseudo-rand))
                                  (rel (ash (* j1 j1) -32))
                                  (rel (- area 1 (ash (* area rel) -32)))
                                  (start-pos (if (or (zerop pass) (= slice (1- +argon2-sync-points+)))
                                                 0
                                                 (* (1+ slice) segment-length)))
                                  (ref-index (mod (+ start-pos rel) lane-length)))
                             (%argon2-fill-block mem (* 128 prev) mem (block-offset ref-lane ref-index)
                                                 mem (* 128 curr)
                                                 (and (plusp pass) (= version #x13)) r z)
                             (setf prev curr)
                             (incf curr))))))))
        ;; C = xor of every lane's last block; tag = H'(C)
        (let ((c (make-array 128 :element-type 'u64 :initial-element 0))
              (cb (make-u8v 1024)))
          (dotimes (lane p)
            (let ((off (block-offset lane (1- lane-length))))
              (dotimes (i 128) (setf (aref c i) (logxor (aref c i) (aref mem (+ off i)))))))
          (dotimes (i 1024)
            (setf (aref cb i) (ldb (byte 8 (* 8 (mod i 8))) (aref c (floor i 8)))))
          (prog1 (argon2-blake2b-long tag-length cb)
            (fill mem 0) (fill c 0) (fill cb 0) (fill r 0) (fill z 0) (fill h0 0)))))))

(defun argon2id (password salt &rest args &key memory iterations parallelism tag-length secret ad version)
  "Argon2id (RFC 9106's recommended variant); keywords as for ARGON2."
  (declare (ignore memory iterations parallelism tag-length secret ad version))
  (apply #'argon2 :argon2id password salt args))
