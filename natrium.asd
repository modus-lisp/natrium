;;;; natrium.asd

;;; secp256k1's and Curve25519's limb widths on modus follow the fixnum: 52 or 51 bits
;;; where a fixnum is 62 bits, 10x26 (MUL26LO/HI) where it is 31 (i386, arm32, ppc32,
;;; riscv32, 68k).
;;; :IF-FEATURE is read when ASDF plans, before any source loads, so the feature is
;;; set here.
#+modus
(when (< most-positive-fixnum (expt 2 40)) (pushnew :modus-limb26 *features*))

(defsystem "natrium/gossamer"
  :description "Memory the collector never moves, for secrets: fixed buffers, a pool of
                scratch, CHECK-FIXED, WIPE.  SBCL static vectors; on modus a locked,
                undumpable mmap arena.  Package GOSSAMER.  Dependency-free, and
                loadable on its own."
  :author "ynniv"
  :license "MIT"
  :components ((:module "src" :components ((:file "gossamer")))))

(defsystem "natrium/core"
  :description "natrium's hashing floor alone: SHA-256, SHA-512/384, HMAC over them, HKDF,
                the OS/hardware entropy and the HMAC-DRBG behind RANDOM-BYTES.  What a
                Schnorr signer needs (secp256k1-fast, cl-nostr/core), without the
                ciphers, curves and other digests -- about a quarter of natrium."
  :author "ynniv"
  :license "MIT"
  :depends-on ("natrium/gossamer")   ; secrets in non-moving memory, wiped on exit
  :serial t
  :components
  ((:module "src"
    :serial t
    :components ((:file "packages")
                 (:file "util")
                 (:file "limb16" :if-feature :modus-limb26) ; 16-bit limbs for SHA-2 on 31-bit fixnums
                 (:file "sha256")
                 (:file "sha512")
                 (:file "hmac")
                 (:file "hkdf")
                 (:file "entropy")
                 (:file "drbg")))))

(defsystem "natrium/chacha20"
  :description "ChaCha20 alone, on natrium/core: what NIP-44 v2 payloads need (with natrium/core's
                HMAC and HKDF), without the rest of the ciphers, curves and digests."
  :author "ynniv"
  :license "MIT"
  :depends-on ("natrium/core")
  :components ((:module "src" :components ((:file "chacha20")))))   ; limb16.lisp comes with natrium/core

(defsystem "natrium/x25519"
  :description "X25519 (RFC 7748) alone, for a small board that wants a TLS key exchange
                without the rest of natrium: the bignum reference, the constant-time
                limb field (5x51 bits, or 10x26 where a fixnum is 31 bits) and the ladder."
  :depends-on ("natrium/core")
  :serial t
  :components ((:module "src"
                :serial t
                :components ((:file "x25519")
                             (:file "fe25519" :if-feature (:not :modus-limb26))
                             (:file "fe25519-26" :if-feature :modus-limb26)
                             (:file "x25519-ct")))))

(defsystem "natrium"
  :description "A dependency-free, portable Common Lisp implementation of the
                modern constant-time crypto suite (the NaCl/libsodium primitive
                set): SHA-2 + HMAC, ChaCha20-Poly1305, X25519, Ed25519.  No FFI,
                no external libraries.  Secret-key paths use a constant-time
                discipline; hot arithmetic is factored so a native intrinsic
                backend (widening multiply / add-with-carry) can slot in behind
                the portable reference, which stays as the differential oracle.
                natrium/core is its hashing floor (SHA-2, HMAC, HKDF, the DRBG);
                this adds the other digests, PBKDF2, the ciphers and the curves."
  :version "0.1.0"
  :author "ynniv"
  :license "MIT"
  :depends-on ("natrium/core" "natrium/chacha20" "natrium/x25519")
  :serial t
  :components
  ((:module "src"
    :serial t
    :components ((:file "digests")
                 (:file "blake3")
                 (:file "blake2b")
                 (:file "argon2")
                 (:file "pbkdf2")
                 (:file "poly1305")
                 (:file "aead")
                 (:file "aes")
                 (:file "ed25519")
                 (:file "ed25519-ct")
                 ;; Noise IK over a caller-supplied DH group (no curve dependency).
                 (:file "noise"))))
  :in-order-to ((test-op (test-op "natrium/test"))))

(defsystem "natrium/secp256k1"
  :description "secp256k1 (was secp256k1-fast): ECDSA (RFC 6979) + BIP340 Schnorr, with
                Jacobian + Shamir scalar multiplication and FIPS ECDH.  The field layer is
                a portable integer reference, with limb backends behind it: SBCL VOPs on
                x86-64 and arm64, modus's %MUL-SPLIT intrinsic.  Packages SECP256K1-FAST,
                SECP256K1-FAST.SCHNORR, SECP256K1-FAST.HASH and SECP256K1-FAST.ECDH (their
                names unchanged by the move).  On natrium/core alone: Nostr's and
                Bitcoin's signatures without natrium's ciphers and other curves."
  :author "ynniv"
  :license "MIT"
  :depends-on ("natrium/core")   ; secrets in fixed memory (gossamer); one streaming SHA-2 + HMAC
  :serial t
  :components
  ((:module "secp256k1/src"
    :serial t
    :components ((:file "packages")
                 (:file "sha256")
                 (:file "hmac")
                 (:file "field")
                 (:file "scalar")
                 (:file "point")
                 (:file "ecdsa")
                 (:file "schnorr")
                 ;; Inline-asm field + limb scalar-mult backend (SBCL VOPs; on modus
                 ;; the %MUL-SPLIT intrinsic).
                 ;; The per-architecture VOP file comes FIRST (the VOPs must be
                 ;; registered before their callers compile), then field-limb.lisp
                 ;; — the architecture-neutral backend that calls those VOPs and
                 ;; redefines secp-mul-point / secp-mul-2 to run on limb arrays.
                 ;; Each arch supplies the same five VOPs (%mul256 %reducep %fadd
                 ;; %fsub %montredn); field-limb.lisp names only those symbols.
                 ;; Portable field.lisp / point.lisp stay as the fallback +
                 ;; differential oracle (and validate the VOPs on every arch).
                 ;; The limb field layer the rest is written against: 4x64-bit
                 ;; limbs over those VOPs on SBCL, 5x52-bit fixnum limbs over the
                 ;; %MUL-SPLIT intrinsic on modus.  Same interface either way.
                 (:file "field-vops-x86-64"  :if-feature (:and :sbcl :x86-64))
                 (:file "field-vops-aarch64" :if-feature (:and :sbcl :arm64))
                 (:file "fe-sbcl" :if-feature (:and :sbcl (:or :x86-64 :arm64)))
                 (:file "fe-modus" :if-feature (:and :modus-mul-split (:not :modus-limb26)))
                 (:file "fe-modus26" :if-feature :modus-limb26)
                 (:file "field-limb" :if-feature (:or (:and :sbcl (:or :x86-64 :arm64))
                                                      :modus-mul-split))
                 ;; constant-time k*G for secret scalars (overrides the portable
                 ;; CT-MUL-G fallback); needs the branchless limb field ops.
                 (:file "ct" :if-feature (:or (:and :sbcl (:or :x86-64 :arm64))
                                              :modus-mul-split))
                 ;; Last: wraps the entry points above in per-thread scratch.
                 (:file "threadsafe" :if-feature (:or (:and :sbcl (:or :x86-64 :arm64))
                                                      :modus-mul-split))
                 ;; FIPS secp256k1 ECDH and SEC1 codec (the Noise protocol itself is natrium.noise).
                 (:file "ecdh")
                 ;; every operation that takes a private key; needs the constant-time
                 ;; limb backend, so it does not exist where that backend does not
                 (:file "secret" :if-feature (:or (:and :sbcl (:or :x86-64 :arm64))
                                                  :modus-mul-split)))))
  :in-order-to ((test-op (test-op "natrium/secp256k1/test"))))

(defsystem "natrium/secp256k1/test"
  :description "Self-contained correctness tests: SHA-256/HMAC vectors, BIP340
                Schnorr vectors, ECDSA round-trips, field/curve laws, the limb backend
                against the portable oracle, ECDH."
  :depends-on ("natrium/secp256k1")
  :serial t
  :components ((:module "secp256k1/test" :components ((:file "test"))))
  :perform (test-op (o c) (uiop:symbol-call '#:secp256k1-fast.test '#:run-all)))

(defsystem "natrium/sqisign"
  :description "SQIsign (NIST round 3, level I): keygen, sign, verify — a port of the pure-Rust
                sqisign-rs / sqisign-verify 0.6.1, gated layer by layer on vectors
                from those crates (test/sqisign-oracle).  Reference backend:
                residues as Lisp integers, NOT constant-time yet."
  :depends-on ("natrium")
  :serial t
  :components ((:module "src/sqisign"
                :serial t
                :components ((:file "package")
                             (:file "fp")
                             (:file "ec")
                             (:file "ec-isogeny")
                             (:file "ec-basis")
                             (:file "ec-pairing")
                             (:file "theta")
                             (:file "verify")
                             (:file "rng")
                             (:file "mp")
                             (:file "quat")
                             (:file "lll")
                             (:file "quat-ideal")
                             (:file "qlapoty")
                             (:file "id2iso")
                             (:file "sign")))))

(defsystem "natrium/test"
  :description "Correctness tests against published vectors: FIPS 180-4 SHA-256 /
                SHA-512, RFC 4231 HMAC-SHA256 / HMAC-SHA512, Wycheproof edge cases,
                and SHA-1 / RIPEMD-160 / SHA3 / MD5 / SHAKE256 / base64, and BLAKE3."
  :depends-on ("natrium" "natrium/sqisign")
  :serial t
  :components ((:module "test" :components ((:file "gossamer-test") (:file "test")
                                            (:file "digests-test") (:file "blake3-test") (:file "argon2-test")
                                            (:file "sqisign-test"))))
  ;; Each RUN signals an error on a failure: test-op ignores what PERFORM returns.
  :perform (test-op (o c) (uiop:symbol-call '#:natrium.test '#:run-all)
                          (uiop:symbol-call '#:natrium.test '#:run-wycheproof)
                          (uiop:symbol-call '#:natrium.digests-test '#:run)
                          (uiop:symbol-call '#:natrium.blake3-test '#:run)
                          (uiop:symbol-call '#:natrium.argon2-test '#:run)
                          (uiop:symbol-call '#:natrium.sqisign-test '#:run)))
