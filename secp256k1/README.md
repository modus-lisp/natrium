# secp256k1 (natrium/secp256k1, was secp256k1-fast)

**Moved into natrium** (December 2026): load `natrium/secp256k1`.  The packages keep their
names (`secp256k1-fast`, `secp256k1-fast.schnorr`, ...), and the `secp256k1-fast` repository
is now a shim that loads this.  The text below predates the move.

A fast, **dependency-free** secp256k1 in Common Lisp: ECDSA (RFC 6979 deterministic
nonces) and BIP-340 Schnorr, with its own SHA-256 / HMAC. No FFI, no libsecp, no
ironclad — all our own code.

```lisp
(asdf:load-system "secp256k1-fast")

(secp256k1-fast.schnorr:schnorr-verify pubkey32 msg32 sig64)   ; → T / NIL
(secp256k1-fast:ecdsa-verify pubkey-point hash32 r s)          ; → T / NIL
(secp256k1-fast:secp-pubkey privkey-int)                       ; → (x . y)
```

## Status & disclaimer

A clean-room, from-scratch implementation — differential-tested against Bitcoin
Core's script vectors (via [cl-consensus](../cl-consensus)) and byte-identical to
cl-consensus's crypto. It is **research / educational software, not audited.**
Only the secret-scalar operations are constant-time: `CT-MUL-G` (k·G, used for
signing and key derivation) and `CT-MUL-POINT` (a secret scalar times a peer's
point, used for ECDH). The public-data paths (verification, `SECP-MUL-2`) are
variable-time by design, and their hot paths use `(safety 0)`. Those
constant-time paths exist only on the limb backends (SBCL on x86-64 and arm64,
and [modus](https://github.com/modus-lisp/modus)); elsewhere they fall back to
the variable-time code. Do not use this to sign with
keys protecting real funds without an independent side-channel review. No
warranty (see [LICENSE](LICENSE)).

## Design

The point of this package is **performance that's auditable** — the fast path is
checked bit-for-bit against the portable bignum reference in-tree, and
transitively against Bitcoin Core (via cl-consensus's `libbitcoinkernel`
differential regression, which runs on this crypto). That's the opposite of
trusting a black-box FFI to libsecp.

- **`src/field.lisp`** is the base-field (F_p) arithmetic — the *portable integer
  reference* and the differential oracle.
- **`src/field-vops-{x86-64,aarch64}.lisp` + `src/field-limb.lisp`** are the fast
  backend (SBCL VOPs, loaded on SBCL/x86-64 and SBCL/arm64). The two `field-vops-*`
  files each supply the same five inline-assembly primitives — a Comba multiply,
  Solinas reduction for `p = 2²⁵⁶ − 2³² − 977`, limb add/sub, and an SOS Montgomery
  reduction mod `n` — for their architecture (`mul`+`adc` on x86-64; `mul`/`umulh`
  + `adcs` on arm64). **`field-limb.lisp` is the architecture-neutral backend** on
  top: it names only those VOP symbols, so the same file drives every CPU. Field
  elements live in 4×64-bit limb arrays with no per-op allocation. On top:
  **Jacobian** point arithmetic, the **GLV endomorphism** (`φ(x,y) = (β·x,y) =
  λ·P`, halves the doublings), an **addition-chain inverse**, and **wNAF** with a
  static precomputed generator table for the verify hot path. These redefine
  `secp-mul-point` / `secp-mul-2`; the portable `point.lisp` stays as the fallback
  (other architectures) and the oracle — the same oracle validates each
  architecture's VOPs.
- **modus** has no VOPs and a 62-bit fixnum, so a 64-bit limb would be a bignum.
  **`src/fe-modus.lisp`** supplies the same field interface as `fe-sbcl.lisp`
  (the 4x64 wrappers over the VOPs) on **5x52-bit fixnum limbs** — libsecp256k1's
  `field_5x52` layout — with each limb product taken by modus's `%MUL-SPLIT`
  intrinsic (one 64x64→128 multiply), plus a Montgomery product mod n with
  R = 2^260. Elements stay weakly reduced between operations. Everything above
  the field — the point arithmetic, GLV, wNAF, the constant-time paths — is the
  same code on both Lisps. On modus: Schnorr verify ≈ 3 ms, sign ≈ 6 ms (it was
  ~300 / ~440 ms on the portable bignum code).
- **32-bit modus** (i386, arm32, ppc32, riscv32, 68k) has a 31-bit fixnum, so a
  52-bit limb is a bignum there too and `%MUL-SPLIT` falls back to bignum code.
  **`src/fe-modus26.lisp`** is the same interface on **10x26-bit limbs** —
  libsecp256k1's `field_10x26` — over modus's `MUL26LO` / `MUL26HI` intrinsics
  (one 32x32→64 multiply each), with the same R = 2^260 for the Montgomery
  product. `natrium.asd` picks it by fixnum width (feature `:modus-limb26`).
  On i386 modus under qemu-user: Schnorr sign 10.2 s → 0.21 s, verify
  3.4 s → 0.09 s.
- **`src/{ecdsa,schnorr}.lisp`** sit on top; **`src/{sha256,hmac}.lisp`** make it
  self-contained (no ironclad) and MVM-portable.

On an EPYC 7C13 (SBCL): **ECDSA verify ≈ 7–8k/s, Schnorr ≈ 3.3–3.5k/s** per core
— a few× off libsecp256k1 (whose own `field_mul` is 20.8 ns vs our 22 ns — the
field primitives are at parity; the remaining gap is C vs Lisp + libsecp's
hand-tuning, not the math). ~157× over the naïve affine start. Verify is
embarrassingly parallel: ~242k verify/s aggregate at 64 threads (see
`thread-test`). Numbers vary with CPU and SBCL version — reproduce with
`(secp256k1-fast.test:bench)`.

## Layout

```
secp256k1-fast.asd
bin/test                         ; one-command load + self-test (exits non-zero on failure)
src/ packages.lisp
     sha256.lisp hmac.lisp        ; self-contained hashing
     field.lisp scalar.lisp      ; F_p / F_n — portable reference + oracle
     point.lisp                  ; Jacobian, affine public API (portable fallback)
     ecdsa.lisp schnorr.lisp
     field-vops-x86-64.lisp      ; x86-64 field VOPs (mul/reduce/add/sub/montredn) [#+x86-64]
     field-vops-aarch64.lisp     ; arm64 field VOPs — same five primitives        [#+arm64]
     fe-sbcl.lisp                ; the limb field interface over those VOPs (4x64)  [#+sbcl]
     fe-modus.lisp               ; the same interface on 5x52 fixnum limbs        [64-bit modus]
     fe-modus26.lisp             ; ... on 10x26 limbs, MUL26LO/HI                  [32-bit modus]
     field-limb.lisp             ; limb points + GLV + wNAF + chain inverse/sqrt (neutral)
     ct.lisp                     ; constant-time k·G (CT-MUL-G) and k·P (CT-MUL-POINT)
     threadsafe.lisp             ; per-thread scratch around the entry points
     ecdh.lisp                   ; package SECP256K1-FAST.ECDH: FIPS ECDH, SEC1 codec
test/ test.lisp                  ; SHA/HMAC/BIP340 vectors, round-trips, cross-check,
                                 ;   bench, multicore thread-test, CT-MUL-POINT vs
                                 ;   SECP-MUL-POINT on 2198 pairs
```

## Build & test

**No external dependencies** — pure SBCL (its own SHA-256 / HMAC, no FFI, no
ironclad, no libsecp). The VOP backend loads on SBCL/x86-64 and SBCL/arm64;
elsewhere the portable `field.lisp` / `point.lisp` are used.

Make the repo visible to ASDF, either by symlinking it into the Quicklisp
local-projects dir:

```sh
ln -s "$PWD" ~/quicklisp/local-projects/secp256k1-fast
```

or by pushing the repo dir onto the central registry from the REPL:

```lisp
(push #p"/path/to/secp256k1-fast/" asdf:*central-registry*)
(asdf:load-system "secp256k1-fast")
```

Run the test suite — `bin/test` loads the system and runs the self-tests, exiting
non-zero on any failure (a few seconds):

```sh
bin/test
# secp256k1-fast: every test passed
```

It is a Lisp file that runs on `$LISP` (default `sbcl`): `LISP=modus bin/test`. It finds
natrium checked out beside this repo. Equivalently, in a running image:

```lisp
(asdf:test-system "secp256k1-fast")
```

The benchmark (`(secp256k1-fast.test:bench)`) and the multicore verify test
(`(secp256k1-fast.test:thread-test)`) are also available once the test system is
loaded.

## Correctness

- **Authoritative vectors:** SHA-256 (FIPS 180-4), HMAC-SHA256 (RFC 4231), the
  BIP-340 x-only public key for privkey 3, generator `1·G`, `n·G = ∞`.
- **Round-trips:** ECDSA and Schnorr sign→verify, plus tamper-rejection.
- **Limb-backend cross-check:** on x86-64 and arm64 the VOP `fmul!`/`fadd!`/`fsub!`
  are checked against the portable bignum reference over 20k random inputs; the
  full ECDSA/Schnorr suite runs through the limb backend, so it is the
  per-architecture differential oracle for the VOPs.
- **Differential equivalence:** `(secp256k1-fast.test:cross-check 500)` proves the
  output is **byte-for-byte identical** to [cl-consensus](../cl-consensus)'s crypto
  over random inputs — and that implementation is differential-tested bit-for-bit
  against Bitcoin Core's compiled `libbitcoinkernel`. (cl-consensus now re-exports
  *this* crypto, so the cross-check is a self-consistency smoke test; the real
  Bitcoin Core differential lives in cl-consensus's regression suite. This check
  needs the sibling cl-consensus repo loadable and is **not** part of `bin/test`.)

## Done

- **x86-64 SBCL VOP field backend** — `mul`+`adc` Comba multiply + Solinas reduce,
  limb add/sub, all inline asm, no allocation. (ADX `mulx`/`adcx`/`adox` was
  measured *not* to help here — even libsecp's own C regresses with `-march=native`
  on this CPU, and it ships no hand-asm path — so the plain `mul`/`adc` design is
  right.)
- **arm64 (AArch64) SBCL VOP field backend** — the same five primitives in arm64
  inline asm (`mul`/`umulh` + `adcs`/`sbcs`, `csel` for the constant-time
  conditional subtracts). Shares `field-limb.lisp` (GLV/wNAF/inverse) with x86-64;
  the portable reference is the differential oracle that validates it.
- **GLV endomorphism**, **wNAF** (static generator table), **addition-chain
  inverse** — the algorithmic stack that took us to 3.75× of libsecp.
- **Multicore verify** — the fast-path scratch buffers are now thread-local via
  `with-fresh-scratch`, so verification (embarrassingly parallel) scales across
  cores. `(secp256k1-fast.test:thread-test)` exercises it; ~242k verify/s
  aggregate at 64 threads on the EPYC box — well past single-core libsecp. The
  real win for IBD wall-clock.

## FIPS ECDH and the SEC1 codec (`secp256k1-fast.ecdh`)

The FIPS Noise suite uses secp256k1 keys with a particular DH: the shared secret is
SHA-256 over the 32-byte X coordinate of `secret · peer-point` (upstream
`jmcorgan/fips` @ 57bc510, `src/noise/handshake.rs`). `ECDH-X` computes it with
`CT-MUL-POINT`, and `NOISE-DH` hashes it. Public keys travel as 33-byte compressed
SEC1 (`ENCODE-PUBKEY`, `DECODE-PUBKEY`). `KEYPAIR-FROM-SECRET` takes a caller's
32 bytes; this library does not generate randomness, so callers draw their own from
a CSPRNG.

## Roadmap

- **modus-emitted aarch64** for the MVM build (the SBCL arm64 VOPs already land).
- **MVM-native field arithmetic** once MVM is ANSI-CL (shared limb layout). The
  endgame: this is the crypto a bare-metal Lisp Bitcoin node runs.

## License

MIT — see [LICENSE](LICENSE). No warranty; see the disclaimer above.
