;;;; sqisign/rng.lisp — the byte sources SQIsign's randomised routines draw from.
;;;;
;;;; Transcribed from sqisign-verify 0.6.1 src/rng.rs.  An RNG answers RNG-FILL
;;;; (N fresh bytes, or NIL on failure, which callers propagate as NIL) and
;;;; RNG-FILL-DEFAULT (the reference's process-wide "def" domain; a single-stream
;;;; generator serves both from the same stream).
;;;;
;;;;   SHAKE-RNG       SHAKE256(seed || domain) read as one stream
;;;;   SPLIT-RNG       two streams: FILL from DOMAIN, FILL-DEFAULT from DEFAULT
;;;;   DEFAULT-DOMAIN  a view of an RNG whose primary stream is its default domain
;;;;
;;;; Every fill consumes exactly the bytes it returns, as the Rust XofReader does.

(in-package #:natrium.sqisign)

(export '(rng-fill rng-fill-default
          shake-rng make-shake-rng shake-rng-from-parts
          split-rng make-split-rng split-rng-domain split-rng-default
          default-domain make-default-domain default-domain-rng))

(defgeneric rng-fill (rng n)
  (:documentation "N random bytes from RNG's primary stream, or NIL on failure."))

(defgeneric rng-fill-default (rng n)
  (:documentation "N random bytes from RNG's default domain, or NIL on failure.")
  (:method (rng n) (rng-fill rng n)))

(defclass shake-rng ()
  ((state :initarg :state :reader %shake-rng-state))
  (:documentation "SHAKE256 over the concatenated seed parts, read as a stream."))

(defun shake-rng-from-parts (parts)
  "SHAKE256(PARTS[0] || PARTS[1] || ...) as a stream (PARTS: byte vectors)."
  (let ((st (natrium:make-shake256-state)))
    (dolist (p parts) (natrium:sha3-update st p))
    (make-instance 'shake-rng :state st)))

(defun make-shake-rng (seed domain)
  "The reference's PRNG domain DOMAIN derived from SEED: SHAKE256(SEED || DOMAIN)."
  (shake-rng-from-parts (list seed domain)))

(defmethod rng-fill ((r shake-rng) n) (natrium:sha3-squeeze (%shake-rng-state r) n))

(defclass split-rng ()
  ((domain :initarg :domain :reader split-rng-domain)
   (default :initarg :default :reader split-rng-default))
  (:documentation "The protocol step's stream DOMAIN plus the reference's default domain DEFAULT."))

(defun make-split-rng (domain default) (make-instance 'split-rng :domain domain :default default))

(defmethod rng-fill ((r split-rng) n) (rng-fill (split-rng-domain r) n))
;; the default stream is DEFAULT's primary stream (Rust: self.default.fill)
(defmethod rng-fill-default ((r split-rng) n) (rng-fill (split-rng-default r) n))

(defclass default-domain ()
  ((rng :initarg :rng :reader default-domain-rng))
  (:documentation "A view of an RNG whose primary stream is that RNG's default domain."))

(defun make-default-domain (rng) (make-instance 'default-domain :rng rng))

(defmethod rng-fill ((r default-domain) n) (rng-fill-default (default-domain-rng r) n))
(defmethod rng-fill-default ((r default-domain) n) (rng-fill-default (default-domain-rng r) n))
