;;;; limb16.lisp — 32- and 64-bit words as 16-bit FIXNUM limbs, for SHA-2 and ChaCha20 on
;;;; targets whose fixnum is 30 or 31 bits (feature :MODUS-LIMB26: i386, arm32, ppc32, ...).
;;;;
;;;; Why: there a u32 is already a bignum, so the portable SHA-256 conses on every
;;;; addition and rotate, and SHA-512's 32-bit halves (the 64-bit modus path) are no
;;;; better.  A Tungsten|E2 took 6.8 s to SHA-512 four kilobytes.  The ECC got the
;;;; same treatment in secp256k1/src/fe-modus26.lisp; this is the hashes' share.
;;;;
;;;; A word is K limbs of 16 bits, most significant first (K = 2 for SHA-256, 4 for
;;;; SHA-512), held in K variables or K consecutive slots of a fixnum vector.  The
;;;; rounds are written in a small word language that is compiled, at macroexpansion,
;;;; into straight-line fixnum code:
;;;;
;;;;   (WITH-L16 (K (WORD ...)) BODY...)   WORDs become K limb variables each; in BODY:
;;;;   (L16-LET ((TMP EXPR) ...) ASSIGNMENT ...)
;;;;       TMPs are bound in order, then every ASSIGNMENT happens at once (each reads
;;;;       the old values): (WORD EXPR), (:STORE VECTOR INDEX EXPR), or
;;;;       (:LIMBS (VAR ...) EXPR), which sets K ordinary Lisp variables to EXPR's limbs.
;;;;   EXPR: a word or temporary, an integer constant, (REF VECTOR INDEX),
;;;;       (LIMBS FORM ...) -- K Lisp forms, each one limb, MSB first --
;;;;       (ADD E ...) mod 2^(16K), (XOR E ...), (AND E ...), (NOT E),
;;;;       (ROTR E N) and (SHR E N) for a constant N.
;;;;
;;;; Every intermediate is bound to a variable once, so no limb expression is
;;;; evaluated twice.  Bounds: a limb is < 2^16; an ADD column of up to six limbs
;;;; plus a carry stays below 2^19.  Nothing here branches on a value, so the
;;;; constant-time shape of the portable code is kept.

(in-package #:natrium)

(eval-when (:compile-toplevel :load-toplevel :execute)

(defvar *l16-k* 2 "Limbs per word, while a WITH-L16 form expands.")

(defun %l16-vars (base)
  (loop for j below *l16-k* collect (gensym (format nil "~a~d-" base j))))

(defun %l16-shift (limbs n rotate)
  "Limb forms of LIMBS (atoms, MSB first) rotated (ROTATE) or shifted right by N bits."
  (let* ((k (length limbs)) (q (floor n 16)) (r (mod n 16)))
    (flet ((src (j) (cond (rotate (nth (mod j k) limbs))
                          ((>= j 0) (nth j limbs))
                          (t 0))))
      (loop for i below k
            collect (let ((hi (src (- i q))) (lo (src (- i q 1))))
                      (if (zerop r)
                          hi
                          (let ((parts (remove 0 (list (if (eql hi 0) 0 `(ash ,hi ,(- r)))
                                                       (if (eql lo 0) 0
                                                           `(ash (logand ,lo ,(1- (ash 1 r))) ,(- 16 r)))))))
                            (cond ((null parts) 0)
                                  ((null (cdr parts)) (car parts))
                                  (t `(logior ,@parts))))))))))

(defun %l16-compile (expr env)
  "(values BINDINGS LIMBS): LET* bindings, then K atoms (variables or integers), MSB first."
  (cond
    ((symbolp expr)
     (values nil (or (cdr (assoc expr env)) (error "l16: ~s is not a word" expr))))
    ((integerp expr)
     (values nil (loop for j below *l16-k* collect (ldb (byte 16 (* 16 (- *l16-k* 1 j))) expr))))
    (t
     (let ((op (car expr)) (args (cdr expr)) (bindings '()))
       (flet ((sub (e) (multiple-value-bind (b l) (%l16-compile e env)
                         (setf bindings (append bindings b))
                         l))
              (done (name forms)
                (let ((vars (%l16-vars name)))
                  (values (append bindings (mapcar #'list vars forms)) vars))))
         (ecase op
           (limbs (done "L" args))
           (ref
            (destructuring-bind (vec index) args
              (let ((base (gensym "BASE")))
                (setf bindings (list (list base `(* ,*l16-k* ,index))))
                (done "R" (loop for j below *l16-k* collect `(aref ,vec (+ ,base ,j)))))))
           ((rotr shr)
            (done (symbol-name op) (%l16-shift (sub (first args)) (second args) (eq op 'rotr))))
           ((xor and)
            (let ((cols (mapcar #'sub args)) (fn (if (eq op 'xor) 'logxor 'logand)))
              (done (symbol-name op) (apply #'mapcar (lambda (&rest ls) `(,fn ,@ls)) cols))))
           (not
            (done "NOT" (mapcar (lambda (l) `(logxor ,l #xffff)) (sub (first args)))))
           (add
            (let* ((cols (mapcar #'sub args))
                   (k *l16-k*)
                   (sums (loop repeat k collect (gensym "S")))
                   (outs (%l16-vars "ADD")))
              ;; least significant limb first: each column takes the previous one's carry
              (loop for j from (1- k) downto 0
                    for carry = nil then `(ash ,(nth (1+ j) sums) -16)
                    do (setf bindings
                             (append bindings
                                     (list (list (nth j sums)
                                                 `(+ ,@(mapcar (lambda (c) (nth j c)) cols)
                                                     ,@(when carry (list carry))))
                                           (list (nth j outs) `(logand ,(nth j sums) #xffff))))))
              (values bindings outs)))))))))

(defun %l16-let (env tmps assignments)
  (let ((bindings '()) (env env) (setqs '()) (stores '()))
    (dolist (tmp tmps)
      (multiple-value-bind (b l) (%l16-compile (second tmp) env)
        (setf bindings (append bindings b))
        (push (cons (first tmp) l) env)))
    (dolist (a assignments)
      (case (first a)
        (:limbs
          (destructuring-bind (vars e) (rest a)
            (multiple-value-bind (b l) (%l16-compile e env)
              (setf bindings (append bindings b))
              (loop for v in vars for x in l do (push v setqs) (push x setqs)))))
        (:store
          (destructuring-bind (vec index e) (rest a)
            (multiple-value-bind (b l) (%l16-compile e env)
              (let ((base (gensym "BASE")))
                (setf bindings (append bindings b (list (list base `(* ,*l16-k* ,index)))))
                (loop for x in l for j from 0
                      do (push `(setf (aref ,vec (+ ,base ,j)) ,x) stores))))))
        (t
          (multiple-value-bind (b l) (%l16-compile (second a) env)
            (setf bindings (append bindings b))
            (loop for v in (or (cdr (assoc (first a) env)) (error "l16: ~s is not a word" (first a)))
                  for x in l do (push v setqs) (push x setqs))))))
    `(let* ,bindings
       ,@(nreverse stores)
       ,@(when setqs `((psetq ,@(nreverse setqs))))
       nil)))
)

(defmacro with-l16 ((k (&rest words)) &body body)
  "BODY with each of WORDS as K 16-bit limb variables, and L16-LET in scope."
  (let* ((*l16-k* k)
         (env (mapcar (lambda (w) (cons w (%l16-vars (symbol-name w)))) words)))
    `(let ,(loop for (nil . vars) in env append (mapcar (lambda (v) (list v 0)) vars))
       (macrolet ((l16-let (tmps &rest assignments)
                    (let ((*l16-k* ,k)) (%l16-let ',env tmps assignments))))
         ,@body))))

(defun %l16-split-into (vec start value k)
  "Store VALUE (an integer below 2^(16K)) as K limbs at VEC[START..]; returns VEC."
  (dotimes (j k vec)
    (setf (aref vec (+ start j)) (ldb (byte 16 (* 16 (- k 1 j))) value))))

(defun %l16-table (words k)
  "WORDS (integers) as one simple-vector of K limbs each."
  (let ((v (make-array (* k (length words)) :initial-element 0)))
    (loop for w across (coerce words 'vector) for i from 0
          do (%l16-split-into v (* k i) w k))
    v))
