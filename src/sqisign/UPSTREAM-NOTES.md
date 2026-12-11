# Upstream behaviour the port copies on purpose

The SQIsign port reproduces sqisign-rs / sqisign-verify 0.6.1 bit for bit,
because Scruple wallets derive keys through `sqisign_rs::generate` and a Lisp
keygen must give the same bytes. Where the Rust code does something
surprising, the Lisp code does the same thing. This file records those
cases so nobody "fixes" one by accident, and so we can check whether any of
them is reachable on the keygen/sign path.

## `Ibz::invmod` reads limbs of the modulus above the modulus's bound

**Where.** `sqisign-rs-0.6.1/src/mp/gcd.rs`, `Ibz::invmod`; Lisp
`ibz-invmod` in `mp.lisp`.

**What.** An `Ibz` is a 30-limb container plus a `bitlen` bound. Only the
first `nlimbs(bitlen)` limbs are meant to count. `invmod(self, m)` runs its
Lehmer gcd over `l = nlimbs(max(self.bitlen, m.bitlen))` limbs of
`m.limbs`. When `self`'s bound spans more limbs than `m`'s, the gcd reads
limbs of `m` that lie above `m`'s bound. The final reduction,
`coeff.modulo(m)`, uses the real `m`.

**How a modulus gets non-zero limbs above its bound.** `mod2exp(exp)` calls
`set_bound(exp + 1)` and then zeroes only the limbs inside
`nlimbs(exp + 1)`. A decreasing `set_bound` does not clear the limbs above
the new width either. Starting from a negative value, the limbs above keep
the all-ones sign extension. So `m = x.mod2exp(e)` with `x < 0` is a small
positive number whose container still holds ...ffff above it. If it is then
used as `m` with a wider `self`, the gcd runs on a huge, different number.

**Effect.** In the oracle's 292 cases of exactly this shape
(`mp-invh` lines in `test/sqisign-vectors/mp.txt`, from
`test/sqisign-oracle/src/mp_layer.rs`), 143 differ from the true inverse:

| outcome | cases |
|---|---|
| agrees with the true inverse | 149 |
| returns a value that is not an inverse | 109 |
| returns `None` although an inverse exists | 18 |
| returns a value although no inverse exists | 16 |

Smallest witnesses (m bound / a bound in bits):

- Wrong value: m = 808 (bound 11, from a negative via `mod2exp(10)`),
  a = -324518553658426726783156020576255 (bound 109). Rust returns 577.
  The inverse is 545.
- Missing inverse: m = 25284117551 (bound 39, `mod2exp(38)`),
  a = -24921265270017031336261447190020819263150458269434476817467937231
  (bound 252). Rust returns `None`. The inverse is 17477691285.
- Bogus inverse: m = 488640302769 (bound 40, `mod2exp(39)`),
  a = -133150734037144501638 (bound 73). gcd(a, m) != 1, but Rust returns
  149847792712.

**The port.** `ibz-invmod` reads the modulus's hidden limbs (the `hi` slot
of the Lisp `ibz`) exactly as Rust does. The `mp-invh` vectors check that
the Lisp output matches Rust's, wrong answers included.

**Is it reachable when signing?** Not yet known. It needs a modulus built
from a negative value by `mod2exp` or a narrowing `set_bound`, used with a
wider operand. Moduli that are fresh, such as `one().mul_2exp(f)`, are
safe. Call sites to audit while porting quat/, id2iso/ and sqisign.rs:

- `quat/qlapoty.rs:59` `c.invmod(&n4div)`
- `quat/qlapoty.rs:393` `lambda.invmod(&quadn)`
- `quat/ideal.rs:84` `s.add(&s).invmod(norm)`
- `quat/ideal.rs:189` `s.invmod(norm)`
- `quat/ideal.rs:230, 311, 312` `Ibz::crt(..)` (calls `m1.invmod(m2)`)
- `quat/ideal.rs:301` `u2.add(&v2).invmod(&b.norm)`
- `quat/dim2.rs:80` `det.invmod(m)`
- `sqisign.rs:329` `ideal_skchall.norm.invmod(&remain)`
- `sqisign.rs:354` `deg_odd.invmod(&remain)`
- `id2iso/mod.rs:350` `d1.invmod(&two_e)` (`two_e` is fresh: safe)

If a reachable site turns up, keep copying the Rust behaviour (byte-exact
keys are the point), and report it upstream with the witnesses above.

**Audit, 2026-12-11 (signing side ported).** Not observed. The Lisp
`ibz-invmod` was wrapped to flag any call whose modulus has a non-zero
container limb inside the width the gcd reads. Over a sweep of 600 `quat`,
300 `qlap` and 80 `id2iso` oracle cases, 200 complete keygens and 40
complete signatures (all matching Rust byte for byte), it saw 134026
`invmod` calls and 0 such moduli. That is evidence, not a proof: every
modulus at the sites above is a non-negative value (an ideal norm, a gcd
or quotient of non-negative values, a power of two), and only a negative
value narrowed by `mod2exp` / `set_bound` leaves all-ones limbs behind.
The port still copies the behaviour.

**Why upstream's tests miss it.** `sqisign-rs-0.6.1/tests/mp_props.rs`
checks `invmod` against num-bigint: 200 random pairs per container size,
asserting a true inverse or a correct `None`. But the modulus is always
`b.abs()` of a freshly generated integer, whose container is clean above
its bound. `mod2exp` is tested separately, for its value only, and its
output is never fed to `invmod`. The comparison helper `to_big` reads only
the active limbs, so leftover limbs above the bound are invisible to every
property test. The bug sits in the gap between two functions that are each
tested. The crate also reproduces the reference's 300 known-answer vectors
byte for byte. So on those 300 keygen/sign runs either the quirk never
fires, or the C reference behaves the same way; we have not checked which.

## Other representation effects the port copies

Reported by the `mp` port and pinned by the `mp*` vectors. These are
deliberate in the reference or harmless, but each one changes values or
bounds:

- `normalise` never folds -2^(bitlen-1) to zero, despite its doc comment
  (that branch is unreachable). The same goes for `set`.
- `div_2exp` is a logical shift of the active limbs. A negative value can
  come out positive and not floored when the limb count does not shrink.
- `modulo`'s result bound is `b.bitlen`, or `b.bitlen + 1` when `a` is
  negative with a non-zero remainder.
- `xgcd` sets each Bezout coefficient's bound to its bitsize + 1 without
  renormalising. `invmat` caps operand bounds at e + 1 by plain re-view.
- `sqrt_m1_mod` never converts into Montgomery form, so it returns
  (x·R^-1)^((p-1)/4) with R = 2^(61·numwords). That is still a square root
  of -1, but not the one the textbook formula gives.
- `ct_shift`, `ct_shl` and `ct_highmul_s` silently drop word shifts beyond
  `max_shift`.
- `cswap` with a partial mask also swaps the hidden limbs.
- `rand_interval(a, b)` draws `(b.bitlen + 64 + 7) / 8` bytes: it depends on
  `b`'s bound, not its value. This is why the port tracks every bound.

## Found while porting the signing side

- **`sample_from_ball` can loop forever.** Its rejection loop
  (`quat/lattice.rs`) only stops on a non-zero vector of norm at most the
  radius; if the parallelogram is non-trivial but the ball holds no such
  vector, it never returns. That happens for radii below about `sqrt(p)`
  relative to the ideal norm. The protocol's radius, `2^195 - 1` on
  products of two ~178-bit-norm ideals, is far above it. The port copies
  the loop. (Found when an oracle test used radius `2^150`: Rust and Lisp
  both spin.)
- **A decoded secret key signs with different bounds than a fresh one.**
  `keygen` sets the secret ideal's bounds to `8 * 41 + 1 = 329`;
  `secret_key_from_bytes` reads them with `sig_ibz_from_bytes`, bound
  `64 * ceil(41 / 8) + 1 = 385`. Bounds decide how many bytes later draws
  read, so the two keys need not give the same signature for the same
  seed. Scruple always signs from the decoded bytes; `sqisign-sign` does
  the same.
- **`Signature::compress` panics on an even determinant** (`expect` in
  sqisign-verify `types.rs`), which a signature from `sign` never has.
  Scruple calls it after a successful `sign`. The Lisp `sqisign-sign`
  treats a NIL from `compress-signature` as one more failed attempt.
- **rand_chacha's `fill_bytes` consumes whole 32-bit words.** A fill whose
  length is not a multiple of 4 drops the rest of its last word
  (`fill_via_u32_chunks`). Keygen and sign draw 48 bytes, so it never shows
  there; `chacha20-rng` copies it anyway.
