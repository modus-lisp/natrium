//! The `mp` and `rng` layers: sqisign-rs 0.6.1 `mp` (the fixed-precision Ibz of
//! the signing side) and sqisign-verify's SHAKE256 streams. An Ibz prints as
//! `BOUND:HEX`, BOUND its get_bound() in hex, HEX its active limbs
//! (nlimbs(BOUND) of them) as a big-endian two's complement hex integer.
//! Small machine integers print in decimal.
use rand_chacha::ChaCha20Rng;
use rand_core::RngCore;
use sqisign_rs::mp;
use sqisign_rs::mp::{DefaultDomain, Rng, ShakeRng, SplitRng};

const N: usize = 30;
type Z = mp::Ibz<N>;
const MAXB: i32 = (N as i32) * 64;

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }
fn nl(b: i32) -> usize { ((b + 63) / 64) as usize }

fn zh(x: &Z) -> String {
    let b = x.get_bound();
    let n = nl(b);
    let mut bytes = vec![0u8; 8 * n];
    x.to_le_bytes(&mut bytes);
    bytes.reverse();
    format!("{:x}:{}", b, hex(&bytes))
}
fn oz(x: &Option<Z>) -> String { x.as_ref().map(zh).unwrap_or_else(|| "none".into()) }
fn fl(b: bool) -> &'static str { if b { "1" } else { "0" } }
fn ord(o: core::cmp::Ordering) -> i32 { o as i32 }

fn below(rng: &mut ChaCha20Rng, n: u32) -> u32 { if n == 0 { 0 } else { rng.next_u32() % n } }

/// A non-negative value of exactly `bits` bits at most, with its from_le_bytes bound.
fn mag(rng: &mut ChaCha20Rng, bits: u32) -> Z {
    let len = bits.div_ceil(8) as usize;
    let mut v = vec![0u8; len];
    rng.fill_bytes(&mut v);
    if bits % 8 != 0 && len > 0 { v[len - 1] &= (1u8 << (bits % 8)) - 1; }
    Z::from_le_bytes(&v)
}

/// A random Ibz of at most `maxbits` value bits: varied signs and bounds,
/// edge values, and a few non-normalised limb patterns.
fn rz(rng: &mut ChaCha20Rng, maxbits: u32) -> Z {
    let kind = below(rng, 20);
    let bits = below(rng, maxbits + 1);
    let mut v = mag(rng, bits);
    if below(rng, 2) == 1 { v = v.neg(); }
    let bs = v.bitsize();
    let room = MAXB - 1;
    let pick = |rng: &mut ChaCha20Rng, lo: i32, hi: i32| -> i32 { lo + below(rng, (hi - lo + 1).max(1) as u32) as i32 };
    match kind {
        0 => Z::zero().with_bound(pick(rng, 1, 200)),
        1 => Z::one().with_bound(pick(rng, 2, 200)),
        2 => Z::one().neg().with_bound(pick(rng, 1, 200)),
        3 => { // +-(2^(b-1) - 1): the largest magnitude the bound allows
            let b = pick(rng, 2, (maxbits as i32).max(2));
            let m = Z::one().mul_2exp((b - 1) as u32).sub(&Z::one()).with_bound(b);
            if below(rng, 2) == 1 { m.neg() } else { m }
        }
        4 => { // -2^(b-1): the one value the bound cannot negate
            let b = pick(rng, 2, (maxbits as i32).max(2));
            Z::one().mul_2exp((b - 1) as u32).neg().with_bound(b)
        }
        5 => { // a logical-shift artefact: div_2exp of a negative value
            let k = pick(rng, 1, 70) as u32;
            v.with_bound((bs + 1 + pick(rng, 0, 40)).min(room)).div_2exp(k)
        }
        6 | 7 => v.with_bound((nl(bs + 1) as i32 * 64).min(room)),
        8 | 9 | 10 => v.with_bound(bs + 1),
        11 => v,
        _ => v.with_bound((bs + 1 + pick(rng, 0, 90)).min(room)),
    }
}

fn rpos(rng: &mut ChaCha20Rng, maxbits: u32) -> Z { let x = rz(rng, maxbits); if x.is_positive() { x } else { x.neg().with_bound(x.get_bound() + 1) } }
fn rnz(rng: &mut ChaCha20Rng, maxbits: u32) -> Z { loop { let x = rz(rng, maxbits); if !x.is_zero() { return x; } } }

fn i32r(rng: &mut ChaCha20Rng) -> i32 {
    match below(rng, 8) { 0 => i32::MIN, 1 => 0, 2 => -1, 3 => (rng.next_u32() % 1000) as i32 - 500, _ => rng.next_u32() as i32 }
}
fn i64r(rng: &mut ChaCha20Rng) -> i64 {
    match below(rng, 8) { 0 => i64::MIN, 1 => 0, 2 => -1, 3 => i64::MAX, _ => rng.next_u64() as i64 }
}
fn u64r(rng: &mut ChaCha20Rng) -> u64 {
    match below(rng, 8) { 0 => 0, 1 => u64::MAX, 2 => 1u64 << 63, 3 => rng.next_u64() >> below(rng, 64), _ => rng.next_u64() }
}

fn seed(rng: &mut ChaCha20Rng) -> Vec<u8> { let mut s = vec![0u8; 48]; rng.fill_bytes(&mut s); s }
fn split(seed: &[u8]) -> SplitRng<ShakeRng, ShakeRng> {
    SplitRng { domain: ShakeRng::new(seed, b"key"), default: ShakeRng::new(seed, b"def") }
}
/// 16 bytes from each stream after a call: proves identical consumption.
fn after(r: &mut SplitRng<ShakeRng, ShakeRng>) -> String {
    let mut a = [0u8; 16];
    let mut b = [0u8; 16];
    r.fill(&mut a);
    r.fill_default(&mut b);
    format!("{} {}", hex(&a), hex(&b))
}

/// A probable prime of `bits` bits with the given residue mod 4 (0 for any).
fn prime(rng: &mut ChaCha20Rng, bits: u32, res4: u32) -> Z {
    let mut sr = ShakeRng::new(&seed(rng), b"gen");
    loop {
        let mut c = mag(rng, bits - 1).add(&Z::one().mul_2exp(bits - 1)).with_bound(bits as i32 + 1);
        if c.is_even() { c = c.add(&Z::one()).with_bound(bits as i32 + 1); }
        if res4 != 0 && (c.get() & 3) as u32 != res4 { continue; }
        if c.bitsize() < 3 { continue; }
        if c.probab_prime(30, &mut sr) { return c; }
    }
}

fn ct(count: usize, rng: &mut ChaCha20Rng) {
    for _ in 0..count {
        let (x, y) = (u64r(rng), u64r(rng));
        let (a, b) = (i64r(rng), i64r(rng));
        let (i, j) = (i32r(rng), i32r(rng));
        let (u, v) = (rng.next_u32() >> below(rng, 32), rng.next_u32());
        let s = below(rng, 80);
        let m32 = match below(rng, 3) { 0 => 0u32, 1 => u32::MAX, _ => rng.next_u32() };
        let m64 = match below(rng, 3) { 0 => 0u64, 1 => u64::MAX, _ => rng.next_u64() };
        let c = below(rng, 2) == 1;
        let (mut sx, mut sy) = (x, y);
        mp::swap_u64(m64, &mut sx, &mut sy);
        let (mut si, mut sj) = (i, j);
        mp::swap_i32(m32, &mut si, &mut sj);
        let (mut sa, mut sb) = (a, b);
        mp::swap_i64(m64, &mut sa, &mut sb);
        let (abs, sg) = mp::abs_sign_i64(a);
        let d = if below(rng, 2) == 1 { y | 1 } else { (y >> below(rng, 64)) | 1 };
        println!("mp-ct {x} {y} {a} {b} {i} {j} {u} {v} {s} {m32} {m64} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
            fl(c), mp::is_nonzero(x), mp::is_zero(x), mp::is_lessthan(x, y), mp::limb_bit_length(x), mp::mask(x),
            mp::mask_bool(c), mp::abs64(a), mp::shr_sat64(x, s), mp::max0(i), mp::negate_mask_i32(m32, i),
            sx, sy, si, sj, sa, sb, mp::select32(c, i, j), mp::select_u32(c, u, v), mp::select_u64(c, x, y),
            mp::max(i, j), mp::min(i, j), mp::max_u32(u, v), mp::min_u32(u, v), mp::max_u64(x, y), abs, sg,
            mp::isqrt_32(u), mp::mul_high(a, b), mp::sqr_high(a), d, mp::div_unsigned_nonzero(x, d),
            mp::div_unsigned_nonzero(x, y | 1), mp::barrier(x), mp::barrier_u32(u), mp::barrier_i32(i));
    }
}

fn rng_layer(count: usize, rng: &mut ChaCha20Rng) {
    for i in 0..count {
        let s = seed(rng);
        let dom: &[u8] = match i % 3 { 0 => b"key", 1 => b"com", _ => b"res" };
        let mut r = ShakeRng::new(&s, dom);
        let sizes: Vec<usize> = (0..6).map(|k| match k { 0 => 0, 1 => 135 + i % 3, _ => below(rng, 300) as usize }).collect();
        let mut out = String::new();
        for &n in &sizes { let mut b = vec![0u8; n]; r.fill(&mut b); out.push(' '); out.push_str(&format!("{}:{}", n, if n == 0 { "-".into() } else { hex(&b) })); }
        println!("rng-shake {} {}{}", hex(&s), hex(dom), out);
        // the split routing: domain / default, and DefaultDomain on top of each
        let mut sp = split(&s);
        let (mut a, mut b, mut c, mut d) = ([0u8; 7], [0u8; 9], [0u8; 5], [0u8; 11]);
        sp.fill(&mut a);
        sp.fill_default(&mut b);
        DefaultDomain(&mut sp).fill(&mut c);
        DefaultDomain(&mut sp).fill_default(&mut d);
        let mut e = [0u8; 13];
        DefaultDomain(&mut DefaultDomain(&mut sp)).fill(&mut e);
        let mut sh = ShakeRng::new(&s, b"key");
        let mut f = [0u8; 6];
        DefaultDomain(&mut sh).fill(&mut f);
        println!("rng-split {} {} {} {} {} {} {} {}", hex(&s), hex(&a), hex(&b), hex(&c), hex(&d), hex(&e), hex(&f), after(&mut sp));
    }
}

fn mp_layer(count: usize, rng: &mut ChaCha20Rng) {
    for i in 0..count {
        let big = if i % 5 == 0 { 1800 } else if i % 3 == 0 { 900 } else { 300 };
        // binary arithmetic
        let a = rz(rng, big);
        let b = if i % 7 == 3 { a } else { rz(rng, if i % 4 == 0 { 64 } else { big }) };
        let rb = 1 + below(rng, MAXB as u32) as i32;
        let (q, r) = if b.is_zero() { ("-".to_string(), "-".to_string()) } else { let (q, r) = a.div(&b); (zh(&q), zh(&r)) };
        let md = if b.is_zero() { "-".to_string() } else { zh(&a.modulo(&b)) };
        let dv = if b.is_zero() { "-" } else { fl(a.divides(&b)) };
        println!("mp-bin {} {} {} {} {} {} {} {} {} {} {} {} {:x} {}",
            zh(&a), zh(&b), zh(&a.add(&b)), zh(&a.sub(&b)), zh(&a.mul(&b)), ord(a.cmp(&b)), a.ct_lt_mask(&b),
            q, r, md, dv, zh(&a.gcd(&b)), rb, zh(&a.add_and_set_bound(&b, rb)));
        // division at Burnikel-Ziegler sizes: even-limb divisors, long dividends
        let vb = 64 * (2 + 2 * below(rng, 6)) - below(rng, 64);
        let d = rnz(rng, vb);
        let nbits = (vb + 64 * (1 + below(rng, 12))).min(1850);
        let n = rz(rng, nbits);
        let (q, r) = n.div(&d);
        println!("mp-div {} {} {} {} {} {}", zh(&n), zh(&d), zh(&q), zh(&r), zh(&n.modulo(&d)), fl(n.divides(&d)));
        // xgcd / invmod
        let xa = rz(rng, if i % 4 == 0 { 1500 } else { 400 });
        let xb = rz(rng, if i % 4 == 1 { 1500 } else { 400 });
        let (g, u, v) = xa.xgcd(&xb);
        println!("mp-xgcd {} {} {} {} {}", zh(&xa), zh(&xb), zh(&g), zh(&u), zh(&v));
        let m = match i % 6 { 0 => Z::one().mul_2exp(below(rng, 400) + 1), 1 => Z::one(), _ => rpos(rng, 500).add(&Z::one()) };
        let ia = rz(rng, if i % 3 == 0 { 900 } else { 500 });
        println!("mp-inv {} {} {}", zh(&ia), zh(&m), oz(&ia.invmod(&m)));
        // invmod's modulus over the common width: hidden limbs of a mod2exp'd negative
        let x = rnz(rng, 300).abs().neg().with_bound(200 + below(rng, 800) as i32);
        let e = 2 + below(rng, 120);
        let hm = x.mod2exp(e);
        let ha = rz(rng, 900);
        if !hm.is_zero() { println!("mp-invh {} {:x} {} {} {}", zh(&x), e, zh(&hm), zh(&ha), oz(&ha.invmod(&hm))); }
        // crt
        let m1 = rpos(rng, 300).add(&Z::one());
        let m2 = rpos(rng, 300).add(&Z::one());
        if m1.gcd(&m2).is_one() {
            let (a1, a2) = (rz(rng, 300), rz(rng, 300));
            println!("mp-crt {} {} {} {} {}", zh(&a1), zh(&a2), zh(&m1), zh(&m2), zh(&Z::crt(&a1, &a2, &m1, &m2)));
        }
        // unary
        let a = rz(rng, big);
        let base = 2 + below(rng, 40);
        let cm = if i % 2 == 0 { 0 } else { u64::MAX };
        println!("mp-un {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
            zh(&a), zh(&a.neg()), zh(&a.abs()), a.bitsize(), a.bitsize_ct(), a.two_adic(), fl(a.is_positive()),
            fl(a.is_zero()), fl(a.is_one()), fl(a.is_even()), fl(a.is_odd()), a.get(), a.ct_nonzero_mask(),
            base, a.size_in_base(base), cm, zh(&a.cneg(cm)));
        let e1 = if i % 11 == 0 { 2500 + below(rng, 3000) } else { below(rng, a.get_bound() as u32 + 80) };
        let e2 = if i % 13 == 0 { 2000 + below(rng, 100) } else { below(rng, 300) };
        let e3 = below(rng, (MAXB - 1) as u32);
        println!("mp-sh {} {:x} {:x} {:x} {} {} {}", zh(&a), e1, e2, e3, zh(&a.div_2exp(e1)), zh(&a.mul_2exp(e2)), zh(&a.mod2exp(e3)));
        let nb = below(rng, MAXB as u32 + 1) as i32;
        let mut s1 = a; s1.set_bound(nb);
        let mut s2 = a; s2.set_bound_ct(nb);
        println!("mp-bound {} {:x} {} {} {} {}", zh(&a), nb, zh(&s1), zh(&s2), zh(&a.with_bound(nb)), zh(&a.with_bound_ct(nb)));
        let off = below(rng, 64 * nl(a.get_bound()) as u32 + 200) as i32 - 130;
        println!("mp-ext {} {} {} {}", zh(&a), off, a.extract_u64(off), a.extract_i64(off));
        let k = i32r(rng);
        let rb = 1 + below(rng, MAXB as u32) as i32;
        let k2 = if k == i32::MIN { 7 } else { k };
        println!("mp-int {} {} {:x} {} {}", zh(&a), k, rb, zh(&a.mul_by_int_and_set_bound(k, rb)), zh(&a.add_int_and_set_bound(k2, rb)));
        let y = if i32r(rng) == i32::MIN { 0 } else { (rng.next_u32() as i32) >> below(rng, 32) };
        println!("mp-cmpi {} {} {}", zh(&a), y, ord(a.cmp_i32(y)));
        let pa = rz(rng, 160);
        let pe = below(rng, 9);
        println!("mp-pow {} {} {}", zh(&pa), pe, zh(&pa.pow(pe)));
        let sa = if i % 4 == 0 { let r = rpos(rng, big / 2); let s = r.mul(&r); if i % 8 == 0 { s.sub(&Z::one()) } else { s } } else { rpos(rng, big) };
        if sa.is_positive() { println!("mp-sqrt {} {}", zh(&sa), zh(&sa.sqrt_floor())); }
        let pz = rpos(rng, big);
        let nbytes = below(rng, 8 * nl(pz.get_bound()) as u32 + 12) as usize;
        let mut bytes = vec![0u8; nbytes];
        pz.to_le_bytes(&mut bytes);
        let need = nl(pz.bitsize());
        let nd = need + below(rng, 3) as usize;
        let mut digits = vec![0u64; nd];
        pz.to_digits(&mut digits);
        let dh: Vec<String> = digits.iter().map(|w| format!("{:x}", w)).collect();
        println!("mp-out {} {} {} {} {}", zh(&pz), nbytes, if nbytes == 0 { "-".into() } else { hex(&bytes) }, nd, if nd == 0 { "-".to_string() } else { dh.join(",") });
        let dd = rng.next_u64() >> below(rng, 64) | 1;
        println!("mp-modu64 {} {} {}", zh(&a), dd, a.mod_u64(dd));
        // constructors
        let sx = i64r(rng);
        let sbits = below(rng, 33) as i32;
        let ux = rng.next_u32() >> below(rng, 32);
        let lb = below(rng, 200) as usize;
        let lbytes: Vec<u8> = (0..lb).map(|_| rng.next_u32() as u8).collect();
        let nw = below(rng, 28) as usize;
        let ws: Vec<u64> = (0..nw).map(|_| rng.next_u64()).collect();
        let fb = below(rng, (64 * nw as u32 + 100).min(MAXB as u32 - 1)) as i32;
        let wsh: Vec<String> = ws.iter().map(|w| format!("{:x}", w)).collect();
        let wsj = if nw == 0 { "-".to_string() } else { wsh.join(",") };
        println!("mp-new {} {} {} {} {} {} {} {} {} {} {} {}", sx, sbits, zh(&Z::set(sx, sbits)), ux, zh(&Z::from_u32(ux)),
            if lb == 0 { "-".into() } else { hex(&lbytes) }, zh(&Z::from_le_bytes(&lbytes)), wsj, zh(&Z::from_digits(&ws)), fb, zh(&Z::from_bits(&ws, fb)),
            zh(&Z::zero()));
        // cswap / swap
        let cond = match i % 3 { 0 => 0, 1 => u64::MAX, _ => 0xFFFF_FFFF_0000_0000u64 };
        // a partial mask also swaps the limbs above the bounds: start from fresh
        // integers (neg builds one), whose container holds nothing up there
        let (mut c1, mut c2) = (rz(rng, big).neg().neg(), rz(rng, big).neg().neg());
        let (o1, o2) = (c1, c2);
        Z::cswap(&mut c1, &mut c2, cond);
        let (mut w1, mut w2) = (o1, o2);
        Z::swap(&mut w1, &mut w2);
        println!("mp-cswap {} {} {} {} {} {} {}", zh(&o1), zh(&o2), cond, zh(&c1), zh(&c2), zh(&w1), zh(&w2));
        // the fixed-point layer
        let a = rz(rng, if i % 3 == 0 { 1200 } else { 400 });
        let out = 1 + below(rng, 1200) as i32;
        let mx = below(rng, 1300) as i32;
        let sh = if i % 5 == 0 { mx + 64 * (1 + below(rng, 8) as i32) } else { below(rng, 2 * mx as u32 + 1) as i32 - mx };
        let shl = if i % 5 == 0 { mx + 64 * (1 + below(rng, 8) as i32) } else { below(rng, mx as u32 + 1) as i32 };
        println!("mp-ctsh {} {} {} {:x} {}", zh(&a), sh, mx, out, zh(&a.ct_shift(sh, mx, out)));
        println!("mp-ctshl {} {} {} {:x} {}", zh(&a), shl, mx, out, zh(&a.ct_shl(shl, mx, out)));
        let pl = below(rng, 12) as i32;
        let nq = 1 + below(rng, (N as i32 - pl).min(12) as u32) as i32;
        println!("mp-round {} {:x} {:x} {}", zh(&a), 64 * pl, 64 * nq, zh(&a.ct_round_shift_limb(64 * pl, 64 * nq)));
        let hb = rz(rng, if i % 3 == 0 { 600 } else { 300 });
        let nwords = nl(a.get_bound()) + nl(hb.get_bound()) + 1;
        let p = below(rng, 64 * nwords as u32 + 10) as i32;
        let hout = 1 + below(rng, (64 * nwords.min(N)) as u32) as i32;
        println!("mp-highp {} {} {:x} {:x} {}", zh(&a), zh(&hb), p, hout, zh(&a.ct_highmul_p(&hb, p, hout)));
        println!("mp-highs {} {} {} {} {:x} {}", zh(&a), zh(&hb), sh, mx, hout, zh(&a.ct_highmul_s(&hb, sh, mx, hout)));
        let dpos = loop { let d = rpos(rng, if i % 2 == 0 { 600 } else { 200 }); if !d.is_zero() { break d; } };
        let rp = 64 + below(rng, 900) as i32;
        let nr = below(rng, 5);
        let (w, s) = Z::ct_fp_recip(&dpos, rp, nr);
        println!("mp-recip {} {:x} {} {} {}", zh(&dpos), rp, nr, zh(&w), s);
        // invmat modulo 2^e, operand bounds above and below e + 1
        let ie = 1 + below(rng, 200) as i32;
        let mut ms: Vec<Z> = (0..4).map(|_| rz(rng, 260)).collect();
        let before: Vec<String> = ms.iter().map(zh).collect();
        let (mut r1, mut r2, mut q1, mut q2) = (ms[0], ms[1], ms[2], ms[3]);
        let ok = Z::invmat(&mut r1, &mut r2, &mut q1, &mut q2, ie);
        ms.clear();
        println!("mp-invmat {} {:x} {} {} {} {} {}", before.join(" "), ie, fl(ok), zh(&r1), zh(&r2), zh(&q1), zh(&q2));
    }
}

/// The number-theoretic and randomised functions, on primes found here.
fn mpnt(count: usize, rng: &mut ChaCha20Rng) {
    for i in 0..count {
        let bits = match i % 6 { 0 => 3 + below(rng, 30), 1 => 33 + below(rng, 40), 2 => 128 + below(rng, 30), 3 => 250 + below(rng, 30), _ => 10 + below(rng, 500) };
        let p1 = prime(rng, bits, 1);
        let p3 = prime(rng, bits, 3);
        let s = seed(rng);
        // legendre on an odd prime and an odd composite modulus
        for p in [&p1, &p3, &p1.mul(&p3)] {
            let a = rpos(rng, bits + 40);
            if a.gcd(p).is_one() { println!("mp-leg {} {} {}", zh(&a), zh(p), a.legendre(p)); }
        }
        // pow_mod, x and e below p
        let x = rpos(rng, bits + 20).modulo(&p3);
        let e = rpos(rng, bits + 20).modulo(&p3);
        println!("mp-powmod {} {} {} {}", zh(&x), zh(&e), zh(&p3), zh(&x.pow_mod(&e, &p3)));
        let m = p1.mul(&p3);
        let xm = rpos(rng, 2 * bits).modulo(&m);
        println!("mp-powmod {} {} {} {}", zh(&xm), zh(&e), zh(&m), zh(&xm.pow_mod(&e, &m)));
        // square roots mod p
        for p in [&p1, &p3] {
            let r = rpos(rng, bits + 20).modulo(p);
            let a = if i % 3 == 2 { r } else { r.mul(&r).modulo(p) }; // squares, and random values
            let mut sp = split(&s);
            let got = a.sqrt_mod_p(p, &mut sp);
            println!("mp-sqrtp {} {} {} {} {}", hex(&s), zh(&a), zh(p), oz(&got), after(&mut sp));
        }
        let mut sp = split(&s);
        let got = Z::sqrt_m1_mod(&p1, &mut sp);
        println!("mp-sqrtm1 {} {} {} {}", hex(&s), zh(&p1), oz(&got), after(&mut sp));
        for n in [&p1, &p1.mul(&prime(rng, 20, 1))] {
            println!("mp-sqrtm1v {} {}", zh(n), oz(&Z::sqrt_m1_mod_verified(n)));
        }
        // random intervals
        let (lo, hi) = { let x = rz(rng, bits); let y = rz(rng, bits); if x <= y { (x, y) } else { (y, x) } };
        let mut sp = split(&s);
        let got = Z::rand_interval(&lo, &hi, &mut sp);
        println!("mp-rand {} {} {} {} {}", hex(&s), zh(&lo), zh(&hi), oz(&got), after(&mut sp));
        let mut sp = split(&s);
        let got = Z::rand_interval(&lo, &hi, &mut DefaultDomain(&mut sp));
        println!("mp-randd {} {} {} {} {}", hex(&s), zh(&lo), zh(&hi), oz(&got), after(&mut sp));
        let mm = 1 + below(rng, if i % 2 == 0 { 100 } else { 1 << 30 }) as i32;
        let mut sp = split(&s);
        let got = Z::rand_interval_minm_m(mm, &mut sp);
        println!("mp-randm {} {} {} {}", hex(&s), mm, oz(&got), after(&mut sp));
        // primality: primes, composites, pseudoprimes, small values; extra rounds draw
        let cands: Vec<Z> = vec![
            p1, p3, p1.mul(&p3), p1.mul(&p1), rz(rng, bits), rz(rng, 34),
            Z::from_u32(below(rng, 600)), p1.with_bound(p1.get_bound() + below(rng, 300) as i32),
        ];
        for (k, n) in cands.iter().enumerate() {
            let reps = match (i + k) % 4 { 0 => 1, 1 => 24, 2 => 25 + below(rng, 10), _ => 40 };
            let mut sp = split(&s);
            let r = n.probab_prime(reps, &mut sp);
            println!("mp-prime {} {} {} {} {}", hex(&s), zh(n), reps, fl(r), after(&mut sp));
        }
    }
    // known pseudoprimes and small edge cases
    let spsp: [u64; 14] = [2047, 3277, 4033, 4681, 8321, 561, 1105, 1729, 41041, 3215031751, 25326001, 2152302898747, 3474749660383, 341550071728321];
    let mut extra: Vec<Z> = spsp.iter().map(|&v| Z::from_digits(&[v])).collect();
    for v in [0i64, 1, 2, 3, 4, 5, 9, 25, 509, 511, 521, 523 * 521, 1021, 1031, -7, -2] { extra.push(Z::set(v, 32)); }
    extra.push(Z::from_u32(4294967291)); // largest 32-bit prime
    extra.push(Z::from_u32(65521u32 * 65519));
    // a 3-prime Carmichael number of ~ 190 bits: (6k+1)(12k+1)(18k+1)
    let mut k = Z::one().mul_2exp(60).add(&Z::set(12345, 32));
    let mut sr = ShakeRng::new(b"carmichael", b"gen");
    for _ in 0..5000 {
        let f = |c: i32| k.mul_by_int_and_set_bound(c, 80).add(&Z::one());
        let (a, b, c) = (f(6), f(12), f(18));
        if a.probab_prime(25, &mut sr) && b.probab_prime(25, &mut sr) && c.probab_prime(25, &mut sr) { extra.push(a.mul(&b).mul(&c)); break; }
        k = k.add(&Z::one());
    }
    for (j, n) in extra.iter().enumerate() {
        let s = [j as u8; 48];
        let mut sp = split(&s);
        let reps = if j % 2 == 0 { 30 } else { 10 };
        let r = n.probab_prime(reps, &mut sp);
        println!("mp-prime {} {} {} {} {}", hex(&s), zh(n), reps, fl(r), after(&mut sp));
    }
}

pub fn run(layer: &str, count: usize, rng: &mut ChaCha20Rng) -> bool {
    match layer {
        "mp" => mp_layer(count, rng),
        "mpct" => ct(count, rng),
        "mpnt" => mpnt(count, rng),
        "rng" => rng_layer(count, rng),
        _ => return false,
    }
    true
}
