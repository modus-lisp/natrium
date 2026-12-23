;;;; packages.lisp — natrium

;;; WITHOUT :MODUS-LIMB26 WHERE A FIXNUM IS 31 BITS, SHA-512 WORKS IN 32-BIT HALVES -- bignums there,
;;; stored in fixed scratch the collector neither scans nor updates (gossamer.lisp), so a collection
;;; during a hash leaves the buffers pointing at stale memory.  natrium.asd sets the feature; a build
;;; that loads these files without it (a board's payload) must set it first, and is told so here.
#+(and modus (not modus-limb26))
(eval-when (:compile-toplevel :load-toplevel :execute)
  (when (< most-positive-fixnum (expt 2 40))
    (error "natrium: a fixnum is 31 bits here and :MODUS-LIMB26 is not in *FEATURES*.  Loading ~\
            natrium.asd sets it; a build without the .asd has to, before natrium's first file.")))

(defpackage #:natrium
  (:use #:cl)
  (:documentation
   "natrium — a dependency-free, portable Common Lisp implementation of the modern
    constant-time crypto suite (the NaCl/libsodium primitive set): SHA-2 + HMAC,
    ChaCha20-Poly1305, X25519, Ed25519.  No FFI, no external libraries.  Chosen
    because these primitives are safe to implement without secret-dependent tables
    or branches; secret-key paths are written in a constant-time discipline and
    gated on RFC/NIST/Wycheproof vectors.

    The full primitive set is implemented and vector-gated: SHA-256/384/512 +
    HMAC, HKDF, HMAC-DRBG (CSPRNG), ChaCha20, Poly1305, ChaCha20-Poly1305 AEAD,
    X25519, and Ed25519.  The public curve/field paths ARE the constant-time
    limb backend (fe25519 + the constant-time X25519/Ed25519/Poly1305); each
    keeps its big-integer implementation in-tree as a *-reference differential
    oracle.  The remaining hardening step is a per-architecture intrinsic backend
    (widening multiply / add-with-carry) that lowers the portable limb multiply.")
  (:export
   ;; hashing
   #:sha1 #:sha1-init #:sha1-update #:sha1-final #:sha1-copy-state #:md5 #:md4 #:hmac-md5 #:ripemd160 #:hash160
   #:sha3-256 #:shake256 #:keccak256 #:make-keccak256-state #:make-sha3-256-state #:make-shake256-state #:sha3-update #:sha3-final #:sha3-copy-state #:sha3-squeeze
   #:blake3 #:blake3-derive-key #:make-blake3-state #:blake3-update #:blake3-final #:blake3-copy-state
   #:blake2b #:make-blake2b-state #:blake2b-update #:blake2b-final #:blake2b-copy-state
   #:sha256 #:sha384 #:sha512
   #:sha256-into #:sha384-into #:sha512-into
   #:with-sha256 #:with-sha384 #:with-sha512 #:sha256-update #:sha512-update
   #:sha256-final-into #:sha512-final-into #:make-sha256-state #:sha256-copy-state
   #:hmac #:hmac-sha1 #:hmac-sha256 #:hmac-sha384 #:hmac-sha512
   #:hmac-into #:hmac-sha256-into #:hmac-sha384-into #:hmac-sha512-into
   ;; key derivation
   #:pbkdf2-into
   #:argon2 #:argon2id
   #:hkdf #:hkdf-into #:hkdf-expand-into #:hkdf-extract #:hkdf-expand #:hkdf-sha256 #:hkdf-sha384 #:hkdf-sha512
   ;; entropy + CSPRNG
   #:*os-entropy* #:os-entropy #:random-bytes #:random-bytes-into
   #:drbg-instantiate #:drbg-generate #:drbg-generate-into #:drbg-reseed
   ;; stream cipher + AEAD
   #:chacha20 #:chacha20-block
   #:chacha20-original #:chacha20-original-block #:chacha20-original-xor
   #:poly1305-mac #:poly1305-key-gen
   #:chacha20-poly1305-encrypt #:chacha20-poly1305-decrypt
   ;; AES (constant-time, bit-sliced S-box)
   #:aes-key #:aes-key-p #:make-aes-key #:aes-cmac #:aes-key-wipe #:with-aes-key
   #:aes-encrypt-block #:aes-decrypt-block
   #:aes-cbc-encrypt #:aes-cbc-decrypt-into #:aes-ctr-xor-into
   #:aes-stream #:make-aes-ctr-stream #:make-aes-cfb-stream #:aes-stream-xor #:aes-stream-wipe
   ;; X25519 key agreement
   #:x25519 #:x25519-base #:x25519-keypair
   ;; Ed25519 signatures
   #:ed25519-public-key #:ed25519-sign #:ed25519-verify #:ed25519-keypair
   ;; small helpers
   #:ascii->bytes #:make-u8v #:u8cat #:bytes= #:u8v
   #:base64-encode #:base64-decode))

(defpackage #:natrium.noise
  (:use #:cl)
  (:local-nicknames (#:n #:natrium))
  (:documentation
   "The Noise IK and XK handshakes and transport, generic over the DH group.  The curve
    enters only through a NOISE-SUITE (key generation, encoding, DH, pre-message).
    See src/noise.lisp for the authority and the FIPS deviations it implements.")
  (:export
   #:noise-suite #:make-noise-suite #:noise-suite-name #:noise-suite-ik-name
   #:noise-suite-xk-name #:noise-suite-pubkey-size
   #:noise-error #:noise-error-reason
   #:ik-msg1-size #:ik-msg2-size #:xk-msg1-size #:xk-msg2-size #:xk-msg3-size
   #:make-ik-initiator #:make-ik-responder
   #:ik-write-message-1 #:ik-read-message-1
   #:ik-write-message-2 #:ik-read-message-2
   #:make-xk-initiator #:make-xk-responder
   #:xk-write-message-1 #:xk-read-message-1
   #:xk-write-message-2 #:xk-read-message-2
   #:xk-write-message-3 #:xk-read-message-3
   #:handshake-hash #:hs-remote-epoch #:hs-remote-static #:hs-progress
   #:ik-try-read-message-2 #:xk-try-read-message-2 #:xk-try-read-message-3
   #:handshake-into-session #:session-encrypt #:session-decrypt
   #:session-decrypt-with-counter #:session-handshake-hash
   #:session-current-send-counter #:session-encrypt-with-aad
   #:session-check-replay #:session-decrypt-with-replay-check
   #:session-reset-replay-window #:session-replay
   ;; replay window (replay.rs)
   #:+replay-window-size+ #:replay-window #:make-replay-window
   #:replay-window-highest #:replay-check #:replay-accept #:replay-reset))
