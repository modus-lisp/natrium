;;;; natrium.asd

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
                 (:file "sha256")
                 (:file "sha512")
                 (:file "hmac")
                 (:file "hkdf")
                 (:file "entropy")
                 (:file "drbg")))))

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
  :depends-on ("natrium/core")
  :serial t
  :components
  ((:module "src"
    :serial t
    :components ((:file "digests")
                 (:file "blake3")
                 (:file "pbkdf2")
                 (:file "chacha20")
                 (:file "poly1305")
                 (:file "aead")
                 (:file "aes")
                 (:file "x25519")
                 (:file "fe25519")
                 (:file "x25519-ct")
                 (:file "ed25519")
                 (:file "ed25519-ct")
                 ;; Noise IK over a caller-supplied DH group (no curve dependency).
                 (:file "noise"))))
  :in-order-to ((test-op (test-op "natrium/test"))))

(defsystem "natrium/sqisign"
  :description "SQIsign (NIST round 3, level I) — a port of the pure-Rust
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
                             (:file "mp")))))

(defsystem "natrium/test"
  :description "Correctness tests against published vectors: FIPS 180-4 SHA-256 /
                SHA-512, RFC 4231 HMAC-SHA256 / HMAC-SHA512, Wycheproof edge cases,
                and SHA-1 / RIPEMD-160 / SHA3 / MD5 / SHAKE256 / base64, and BLAKE3."
  :depends-on ("natrium" "natrium/sqisign")
  :serial t
  :components ((:module "test" :components ((:file "gossamer-test") (:file "test")
                                            (:file "digests-test") (:file "blake3-test")
                                            (:file "sqisign-test"))))
  ;; Each RUN signals an error on a failure: test-op ignores what PERFORM returns.
  :perform (test-op (o c) (uiop:symbol-call '#:natrium.test '#:run-all)
                          (uiop:symbol-call '#:natrium.test '#:run-wycheproof)
                          (uiop:symbol-call '#:natrium.digests-test '#:run)
                          (uiop:symbol-call '#:natrium.blake3-test '#:run)
                          (uiop:symbol-call '#:natrium.sqisign-test '#:run)))
