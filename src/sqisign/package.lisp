;;;; sqisign/package.lisp — SQIsign (NIST round 3, `nist-v3`) in Common Lisp.
;;;;
;;;; A port of the pure-Rust sqisign-rs / sqisign-verify 0.6.1 (the versions
;;;; Scruple pins), layer by layer, each layer gated on vectors that
;;;; test/sqisign-oracle writes from those crates.  Level I only for now
;;;; (p = 3*2^324 - 1, 83-byte public keys).
;;;;
;;;; This is the REFERENCE backend: field elements are Lisp integers reduced
;;;; mod p, so it is NOT constant-time.  It is the differential oracle a
;;;; constant-time limb backend will be checked against, as fe25519 is for
;;;; X25519/Ed25519.

(defpackage #:natrium.sqisign
  (:use #:cl)
  (:export
   ;; Fp
   #:+p+ #:+fp-bytes+ #:fp-add #:fp-sub #:fp-neg #:fp-mul #:fp-sqr #:fp-inv #:fp-sqrt
   #:fp-square-p #:fp-half #:fp-div3 #:fp-exp3div4 #:fp-mul-small
   #:fp-encode #:fp-decode #:fp-decode-reduce
   ;; Fp2
   #:fp2 #:make-fp2 #:fp2-re #:fp2-im #:fp2-zero #:fp2-one #:fp2-i #:fp2-from-small
   #:fp2-zero-p #:fp2-one-p #:fp2= #:fp2-add #:fp2-add-one #:fp2-sub #:fp2-neg #:fp2-mul
   #:fp2-sqr #:fp2-mul-small #:fp2-half #:fp2-conjugate #:fp2-inv #:fp2-square-p
   #:fp2-sqrt #:fp2-sqrt-canonical-even #:fp2-mul-by-i #:fp2< #:fp2-sqrt-verify
   #:fp2-batched-inv #:fp2-pow #:fp2-encode #:fp2-decode))
