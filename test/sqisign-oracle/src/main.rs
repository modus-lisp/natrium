//! sqisign-oracle LAYER [COUNT] [SEED] > vectors.txt
//! One case per line: OP then space-separated lowercase hex fields.
use rand_chacha::ChaCha20Rng;
use rand_core::{RngCore, SeedableRng};
use sqisign_verify::{Fp, Fp2, Level1};
mod mp_layer;
mod quat_layer;

type F = Fp<Level1>;
type F2 = Fp2<Level1>;

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }
fn fhex(x: &F) -> String { hex(x.encode().as_ref()) }
fn f2hex(x: &F2) -> String { hex(x.encode().as_ref()) }
fn bit(c: sqisign_verify::fp::Choice) -> &'static str { if bool::from(c) { "01" } else { "00" } }

fn rand_bytes(rng: &mut ChaCha20Rng, n: usize) -> Vec<u8> { let mut v = vec![0u8; n]; rng.fill_bytes(&mut v); v }
fn rand_fp(rng: &mut ChaCha20Rng) -> F { F::decode_reduce(&rand_bytes(rng, 64)) }
fn rand_fp2(rng: &mut ChaCha20Rng) -> F2 { F2 { re: rand_fp(rng), im: rand_fp(rng) } }

fn fp(count: usize, rng: &mut ChaCha20Rng) {
    for i in 0..count {
        // small and edge values first, then random ones
        let a = match i { 0 => F::zero(), 1 => F::one(), 2 => F::one().neg(), _ => rand_fp(rng) };
        let b = rand_fp(rng);
        let raw = rand_bytes(rng, 16 + (i % 80));
        println!("fp {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
            fhex(&a), fhex(&b), fhex(&a.add(&b)), fhex(&a.sub(&b)), fhex(&a.neg()), fhex(&a.mul(&b)),
            fhex(&a.sqr()), fhex(&a.inv()), fhex(&a.sqr().sqrt()), bit(a.is_square()), fhex(&a.half()),
            fhex(&a.div3()), fhex(&a.exp3div4()), hex(&raw), fhex(&F::decode_reduce(&raw)));
        let _ = fhex(&a.mul_small((i as u32) * 7919));
        println!("fp-small {} {:08x} {}", fhex(&a), (i as u32) * 7919, fhex(&a.mul_small((i as u32) * 7919)));
    }
}

fn fp2(count: usize, rng: &mut ChaCha20Rng) {
    for i in 0..count {
        let a = match i { 0 => F2::zero(), 1 => F2::one(), 2 => F2::i_element(),
                          3 => F2 { re: rand_fp(rng), im: F::zero() }, _ => rand_fp2(rng) };
        let b = rand_fp2(rng);
        let sq = a.sqr();
        println!("fp2 {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
            f2hex(&a), f2hex(&b), f2hex(&a.add(&b)), f2hex(&a.sub(&b)), f2hex(&a.mul(&b)), f2hex(&a.sqr()),
            f2hex(&a.inv()), bit(a.is_square()), f2hex(&sq.sqrt()), f2hex(&a.sqrt()), f2hex(&sq.sqrt_canonical_even()),
            bit(a.less_than(&b)), f2hex(&a.mul_by_i(sqisign_verify::fp::Choice::from(1))),
            f2hex(&a.mul_by_i(sqisign_verify::fp::Choice::from(0))), f2hex(&a.half()));
    }
}

use sqisign_verify::ec::{EcBasis, EcCurve, EcPoint};
use sqisign_verify::ec::point as pt;
type P = EcPoint<Level1>;
fn phex(p: &P) -> String { format!("{}{}", f2hex(&p.x), f2hex(&p.z)) }
fn rand_point(rng: &mut ChaCha20Rng) -> P { P::new(rand_fp2(rng), rand_fp2(rng)) }
fn words(rng: &mut ChaCha20Rng, n: usize) -> Vec<u64> { (0..n).map(|_| rng.next_u64()).collect() }
fn whex(w: &[u64]) -> String { w.iter().rev().map(|x| format!("{:016x}", x)).collect() } // big-endian hex integer

fn ec(count: usize, rng: &mut ChaCha20Rng) {
    for i in 0..count {
        let a = rand_fp2(rng);
        let c = if i % 3 == 0 { F2::one() } else { rand_fp2(rng) };
        let mut e = EcCurve::<Level1> { a: a.clone(), c: c.clone(), ..EcCurve::default() };
        if i % 4 == 1 { e.normalize_a24(); }
        let p = rand_point(rng); let q = rand_point(rng); let pq = rand_point(rng);
        let a24 = e.ac_to_a24();
        let (d, s) = pt::xdbladd(&p, &q, &pq, &a24, e.is_a24_computed_and_normalized);
        let kbits = 1 + (i * 37) % 340;
        let k = words(rng, (kbits + 63) / 64);
        let mut e1 = e.clone();
        let m = pt::ec_mul(&p, &k, kbits, &mut e1);
        let mut e2 = e.clone();
        let it = pt::ec_dbl_iter(&p, (i * 7) % 60, &mut e2);
        let (bu, bv, bw) = { let b = pt::ec_points_to_bary_coordinates(&p, &q, &pq); (b.u, b.v, b.w) };
        println!("ec {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
            f2hex(&a), f2hex(&c), if e.is_a24_computed_and_normalized {"01"} else {"00"},
            phex(&p), phex(&q), phex(&pq),
            f2hex(&e.j_inv()), phex(&pt::xdbl_e0(&p)), phex(&pt::ec_dbl(&p, &e)), phex(&pt::xadd(&p, &q, &pq)),
            phex(&d), phex(&s), format!("{:04x}", kbits), whex(&k), phex(&m),
            format!("{:02x}", (i * 7) % 60), phex(&it), format!("{}{}", f2hex(&bu), f2hex(&bv)), f2hex(&bw));
        // flags: two-torsion / four-torsion of random and real points
        println!("ec-tors {} {} {} {} {}", f2hex(&a), f2hex(&c), if e.is_a24_computed_and_normalized {"01"} else {"00"}, phex(&p),
            format!("{}{}", if bool::from(p.is_two_torsion(&e)) {"1"} else {"0"},
                            if bool::from(p.is_four_torsion(&e)) {"1"} else {"0"}));
        // biscalar ladders on a random (inconsistent but deterministic) "basis"
        let b = EcBasis::new(p.clone(), q.clone(), pq.clone());
        let kb = 2 + (i * 13) % 250;
        let s1 = words(rng, (kb + 63) / 64); let s2 = words(rng, (kb + 63) / 64);
        let r1 = pt::ec_biscalar_mul(&s1, &s2, kb, &b, &e);
        let mut ev = e.clone();
        let r2 = pt::ec_biscalar_mul_verif(&s1, &s2, kb, &b, &mut ev);
        let mut el = e.clone(); el.normalize_a24();
        let mw = words(rng, 1 + i % 3);
        let r3 = pt::ec_ladder3pt(&mw, &p, &q, &pq, &el);
        let opt = |r: &Option<P>| r.as_ref().map(phex).unwrap_or_else(|| "none".into());
        println!("ec-bi {} {} {} {} {} {} {:04x} {} {} {} {} {:02x} {} {}",
            f2hex(&a), f2hex(&c), if e.is_a24_computed_and_normalized {"01"} else {"00"},
            phex(&p), phex(&q), phex(&pq), kb, whex(&s1), whex(&s2), opt(&r1), opt(&r2),
            mw.len(), whex(&mw), opt(&r3));
    }
}

use sqisign_verify::ec::{basis, isogeny, normalize};
fn chex(e: &EcCurve<Level1>) -> String { format!("{}{}", f2hex(&e.a), f2hex(&e.c)) }
fn bhex(b: &EcBasis<Level1>) -> String { format!("{}{}{}", phex(&b.p), phex(&b.q), phex(&b.pmq)) }

/// Random supersingular curves: the codomain of a 2^n isogeny out of E0 with
/// kernel P + [k]Q for E0's deterministic 2^n-torsion basis.
fn ecb(count: usize, rng: &mut ChaCha20Rng) {
    for i in 0..count {
        let n = 2 * (1 + (i * 17) % 80) as u32; // even lengths 2..160
        let mut e0 = EcCurve::<Level1>::default();
        let (b0, h0) = basis::ec_curve_to_basis_2f_to_hint(&mut e0, n, 0).unwrap();
        let k = words(rng, 6);
        let ker = pt::ec_ladder3pt(&k, &b0.p, &b0.q, &b0.pmq, &e0).unwrap();
        let cod = isogeny::iso_isogeny_2chain_from(&e0, &ker, n);
        let cod = match cod { Some(c) => c, None => { println!("ecb-iso {} {:02x} {} none", whex(&k), n, phex(&ker)); continue; } };
        println!("ecb-iso {} {:02x} {} {} {:02x}", whex(&k), n, phex(&ker), chex(&cod), h0);
        // bases on the codomain: f, e as in keygen / signing, plus others
        for &(f, e) in &[(250u32, 0u32), (324, 0), (128, 0), (250, 120), (200, 64)] {
            let mut c = cod.clone();
            let r = basis::ec_curve_to_basis_2f_to_hint(&mut c, f, e);
            match r {
                Some((b, hint)) => {
                    let mut c2 = cod.clone();
                    let fb = basis::ec_curve_to_basis_2f_from_hint(&mut c2, f, hint).map(|b| bhex(&b)).unwrap_or("none".into());
                    println!("ecb-hint {} {:04x} {:04x} {} {:02x} {}", chex(&cod), f, e, bhex(&b), hint, fb);
                }
                None => println!("ecb-hint {} {:04x} {:04x} none", chex(&cod), f, e),
            }
        }
        // theta-to-montgomery on a random point, and difference points
        let th = rand_point(rng);
        match normalize::ec_theta_to_montgomery(&th) {
            Some((c, m)) => println!("ecb-theta {} {} {}{}{}{}", phex(&th), chex(&c), f2hex(&m.a), f2hex(&m.b), f2hex(&m.c), f2hex(&m.d)),
            None => println!("ecb-theta {} none", phex(&th)),
        }
        let (dp, dm) = basis::difference_points(&b0.p, &b0.q, &e0);
        println!("ecb-diff {} {} {} {}", phex(&b0.p), phex(&b0.q), phex(&dp), phex(&dm));
        if i % 6 == 0 {
            let mut c = cod.clone();
            let pp1 = basis::ec_basis_p_plus_one(&mut c).map(|b| bhex(&b)).unwrap_or("none".into());
            println!("ecb-pp1 {} {}", chex(&cod), pp1);
        }
    }
}

use sqisign_verify::ec::pairing;
fn sub_words(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len()]; let mut borrow = 0u64;
    for i in 0..a.len() { let (d1, o1) = a[i].overflowing_sub(b[i]); let (d2, o2) = d1.overflowing_sub(borrow); out[i] = d2; borrow = (o1 | o2) as u64; }
    out
}
fn opt_words(r: Option<()>, w: &[u64]) -> String { if r.is_some() { whex(w) } else { "none".into() } }

/// Pairings and 2^e dlogs on random codomains of 2^n isogenies out of E0.
fn pair(count: usize, rng: &mut ChaCha20Rng) {
    let es = [324u32, 250, 128, 64, 17, 5, 2, 1, 323, 200];
    for i in 0..count {
        let n = 2 * (1 + (i * 13) % 60) as u32;
        let mut e0 = EcCurve::<Level1>::default();
        let (b0, _) = basis::ec_curve_to_basis_2f_to_hint(&mut e0, n, 0).unwrap();
        let k = words(rng, 6);
        let ker = pt::ec_ladder3pt(&k, &b0.p, &b0.q, &b0.pmq, &e0).unwrap();
        let cod = if i % 5 == 0 { EcCurve::<Level1>::default() } else {
            match isogeny::iso_isogeny_2chain_from(&e0, &ker, n) { Some(c) => c, None => continue } };
        let mut c = cod.clone();
        let (b324, _) = match basis::ec_curve_to_basis_2f_to_hint(&mut c, 324, 0) { Some(x) => x, None => continue };
        let e = es[i % es.len()];
        let mut c = cod.clone();
        let b = pt::ec_dbl_iter_basis(&b324, (324 - e) as usize, &mut c);
        let mut cw = cod.clone();
        let w = pairing::weil(e, &b.p, &b.q, &b.pmq, &mut cw);
        let mut ct = cod.clone();
        let t = pairing::reduced_tate(e, &b.p, &b.q, &b.pmq, &mut ct);
        println!("pair-w {:04x} {} {} {} {}", e, chex(&cod), bhex(&b), f2hex(&w), f2hex(&t));
        // a second basis R = [a]P + [b]Q, S = [c]P + [d]Q with ad - bc odd
        let (mut sa, mut sb, mut sc, mut sd) = (words(rng, 6), words(rng, 6), words(rng, 6), words(rng, 6));
        if i % 2 == 0 { sa[0] |= 1; sd[0] |= 1; sb[0] &= !1; } else { sa[0] &= !1; sd[0] &= !1; sb[0] |= 1; sc[0] |= 1; }
        let r = pt::ec_biscalar_mul(&sa, &sb, e as usize, &b, &cod);
        let s = pt::ec_biscalar_mul(&sc, &sd, e as usize, &b, &cod);
        let rms = pt::ec_biscalar_mul(&sub_words(&sa, &sc), &sub_words(&sb, &sd), e as usize, &b, &cod);
        if let (Some(r), Some(s), Some(rms)) = (r, s, rms) {
            let rs = EcBasis { p: r, q: s, pmq: rms };
            let mut cd = cod.clone();
            let out = match pairing::ec_dlog_2_tate(&b324, &rs, &mut cd, e) {
                Some(o) => format!("{} {} {} {}", whex(&o[0][..6]), whex(&o[1][..6]), whex(&o[2][..6]), whex(&o[3][..6])),
                None => "none".into(),
            };
            println!("pair-dl {:04x} {} {} {} {} {} {} {} {}", e, chex(&cod), bhex(&b324), bhex(&rs), whex(&sa), whex(&sb), whex(&sc), whex(&sd), out);
            println!("pair-dlc {}", chex(&cd));
        }
        // dlog base the Weil value g (order 2^e when the basis is full)
        let x = words(rng, 6);
        let f = w.pow_vartime(&x);
        let mut sc6 = [0u64; 6];
        let ok = pairing::fp2_dlog_2e(&mut sc6, &f, &w.inv(), e);
        println!("pair-d2e {:04x} {} {} {} {}", e, f2hex(&f), f2hex(&w.inv()), opt_words(ok, &sc6), whex(&x));
        let junk = rand_fp2(rng);
        let ok = pairing::fp2_dlog_2e(&mut sc6, &junk, &w.inv(), e);
        println!("pair-d2e {:04x} {} {} {}", e, f2hex(&junk), f2hex(&w.inv()), opt_words(ok, &sc6));
        match pairing::DlogTable::new(&w, e) {
            Some(tab) => {
                let ok = pairing::fp2_dlog_2e_fixed(&mut sc6, &f, &tab);
                println!("pair-tab {:04x} {} {} {}", e, f2hex(&w), f2hex(&f), opt_words(ok, &sc6));
                let ok = pairing::fp2_dlog_2e_fixed(&mut sc6, &junk, &tab);
                println!("pair-tab {:04x} {} {} {}", e, f2hex(&w), f2hex(&junk), opt_words(ok, &sc6));
            }
            None => println!("pair-tab {:04x} {} {} notable", e, f2hex(&w), f2hex(&f)),
        }
        let g = rand_fp2(rng);
        if pairing::DlogTable::new(&g, e).is_none() { println!("pair-tab {:04x} {} {} notable", e, f2hex(&g), f2hex(&g)); }
    }
}

use sqisign_verify::theta::{chain::theta_chain_compute_and_eval, ChainMode, ThetaCoupleCurve, ThetaCouplePoint, ThetaKernelCouplePoints};
use sqisign_verify::ec::EcIsogEven;
fn mode_name(m: ChainMode) -> &'static str { match m { ChainMode::Both => "both", ChainMode::E1 => "e1", ChainMode::E2 => "e2", ChainMode::Verify => "verify" } }
fn kerhex(k: &ThetaKernelCouplePoints<Level1>) -> String { format!("{}{}{}{}", phex(&k.t1.p1), phex(&k.t1.p2), phex(&k.t2.p1), phex(&k.t2.p2)) }
fn chain_line(n: u32, e12: &ThetaCoupleCurve<Level1>, ker: &ThetaKernelCouplePoints<Level1>, pts: &[ThetaCouplePoint<Level1>], mode: ChainMode) {
    let mut e = e12.clone();
    let ps: String = pts.iter().map(|q| format!("{}{}", phex(&q.p1), phex(&q.p2))).collect::<Vec<_>>().join(",");
    let out = match theta_chain_compute_and_eval(n as u16, &mut e, ker, pts, mode) {
        Some(o) => {
            let imgs: Vec<String> = o.images.iter().take(pts.len()).map(|x| match x { Some(c) => format!("{}{}", phex(&c.p1), phex(&c.p2)), None => "none".into() }).collect();
            format!("{}{} {}", chex(&o.codomain.e1), chex(&o.codomain.e2), if imgs.is_empty() { "-".into() } else { imgs.join(",") })
        }
        None => "none".into(),
    };
    println!("theta {:04x} {} {}{} {} {} {} {}", n, mode_name(mode), chex(&e12.e1), chex(&e12.e2), kerhex(ker), if ps.is_empty() { "-".into() } else { ps }, out, flag_a24(&e));
}
fn flag_a24(e: &ThetaCoupleCurve<Level1>) -> String { format!("{}{}", phex(&e.e1.a24), phex(&e.e2.a24)) }

/// Theta chains as verification runs them, on real Level-I signatures, plus
/// point pushing in the other modes and corrupted kernels.
fn theta(count: usize, rng: &mut ChaCha20Rng) {
    use sqisign_verify::sqisign::{level1, HD_EXTRA_TORSION};
    use sqisign_verify::precomp::EXTRA_TORSION;
    let params = level1();
    for _ in 0..count {
        let (pk, sk) = sqisign_rs::generate::<Level1>(rng);
        let msg = rand_bytes(rng, 32);
        let sig = sk.sign(&msg, rng).unwrap();
        println!("theta-sig {} {} {}", hex(pk.to_bytes().as_ref()), hex(&msg), hex(sig.to_bytes().as_ref()));
        let (pk, sig) = (pk.inner(), sig.inner());
        let f_chall = params.challenge_bits + EXTRA_TORSION;
        let mut e_pk = pk.curve.clone();
        let bas_ea = basis::ec_curve_to_basis_2f_from_hint(&mut e_pk, f_chall, pk.hint_pk).unwrap();
        let mut e_aux = EcCurve::<Level1>::from_a(&sig.e_aux_a).unwrap();
        let kernel = pt::ec_ladder3pt(&sig.chall_coeff[..6], &bas_ea.p, &bas_ea.q, &bas_ea.pmq, &e_pk).unwrap();
        let mut e_chall = isogeny::iso_isogeny_2chain(&EcIsogEven { curve: e_pk, kernel, length: f_chall }).unwrap();
        let reduced_order = params.response_bits + HD_EXTRA_TORSION;
        let mut b_chall = basis::ec_curve_to_basis_2f_from_hint(&mut e_chall, reduced_order, sig.hint_chall).unwrap();
        let b_aux = basis::ec_curve_to_basis_2f_from_hint(&mut e_aux, reduced_order, sig.hint_aux).unwrap();
        let tmp = b_chall.clone();
        let m = &sig.mat_bchall_can_to_bchall;
        b_chall.p = pt::ec_biscalar_mul_verif(&m[0][0][..6], &m[1][0][..6], reduced_order as usize, &tmp, &mut e_chall).unwrap();
        b_chall.q = pt::ec_biscalar_mul_verif(&m[0][1][..6], &m[1][1][..6], reduced_order as usize, &tmp, &mut e_chall).unwrap();
        let e12 = ThetaCoupleCurve { e1: e_chall.clone(), e2: e_aux.clone() };
        let ker = ThetaKernelCouplePoints::from_bases(&b_chall, &b_aux);
        let n = params.response_bits;
        chain_line(n, &e12, &ker, &[], ChainMode::Verify);
        let pts = [ThetaCouplePoint::on_e1(tmp.p.clone()), ThetaCouplePoint::on_e1(tmp.pmq.clone()), ThetaCouplePoint::on_e2(b_aux.q.clone())];
        for mode in [ChainMode::Both, ChainMode::E1, ChainMode::E2] { chain_line(n, &e12, &ker, &pts, mode); }
        // corrupted: swap a kernel generator component, and a mixed (non-zero) point
        let bad = ThetaKernelCouplePoints::from_bases(&b_chall, &EcBasis { p: b_aux.q.clone(), q: b_aux.p.clone(), pmq: b_aux.pmq.clone() });
        chain_line(n, &e12, &bad, &[], ChainMode::Verify);
        chain_line(n, &e12, &ker, &[ThetaCouplePoint::new(tmp.p.clone(), b_aux.p.clone())], ChainMode::Both);
        let mut short = ker.clone();
        short.t1 = short.t1.double(&e12); short.t2 = short.t2.double(&e12);
        chain_line(n - 1, &e12, &short, &pts[..2], ChainMode::Both);
    }
}

/// Verification of real Level-I signatures (uncompressed and compressed),
/// tampered variants, compression and decompression.
fn vfy(count: usize, rng: &mut ChaCha20Rng) {
    use sqisign_verify::{CompressedSignature, PublicKey, Signature};
    let pkv = |pk: &[u8], msg: &[u8], sig: &[u8]| -> &'static str {
        let Ok(pk) = PublicKey::<Level1>::from_bytes(pk) else { return "nopk" };
        if sig.len() == 200 {
            let Ok(s) = Signature::<Level1>::from_bytes(sig) else { return "nodecode" };
            if pk.verify(msg, &s).is_ok() { "01" } else { "00" }
        } else {
            let Ok(s) = CompressedSignature::<Level1>::from_bytes(sig) else { return "nodecode" };
            if pk.verify_compressed(msg, &s).is_ok() { "01" } else { "00" }
        }
    };
    let mut prev_pk: Option<Vec<u8>> = None;
    for i in 0..count {
        let (pk, sk) = sqisign_rs::generate::<Level1>(rng);
        let msg = rand_bytes(rng, (i * 7) % 70);
        let sig = sk.sign(&msg, rng).unwrap();
        let pkb = pk.to_bytes().to_vec();
        let sb = sig.to_bytes().to_vec();
        let cs = sig.compress();
        let cb = cs.to_bytes().to_vec();
        println!("vfy-cmp {} {}", hex(&sb), hex(&cb));
        let dec = cs.decompress(&pk).map(|s| hex(s.to_bytes().as_ref())).unwrap_or("none".into());
        println!("vfy-dec {} {} {}", hex(&pkb), hex(&cb), dec);
        let mut cases: Vec<(Vec<u8>, Vec<u8>, Vec<u8>)> = vec![(pkb.clone(), msg.clone(), sb.clone()), (pkb.clone(), msg.clone(), cb.clone())];
        let mut m2 = msg.clone(); if m2.is_empty() { m2.push(0) } else { m2[0] ^= 1 }
        cases.push((pkb.clone(), m2.clone(), sb.clone()));
        cases.push((pkb.clone(), m2, cb.clone()));
        for &pos in &[0usize, 85, 100, 150, 183, 190, 198, 199] { let mut t = sb.clone(); t[pos] ^= 1 << (i % 8); cases.push((pkb.clone(), msg.clone(), t)); }
        for &pos in &[0usize, 81, 82, 110, 156, 160, 172, 173, 174, 175] { let mut t = cb.clone(); t[pos] ^= 1 << (i % 8); cases.push((pkb.clone(), msg.clone(), t)); }
        let mut badpk = pkb.clone(); badpk[82] ^= 1; cases.push((badpk, msg.clone(), cb.clone()));
        let mut badpk = pkb.clone(); badpk[40] ^= 2; cases.push((badpk, msg.clone(), sb.clone()));
        if let Some(o) = &prev_pk { cases.push((o.clone(), msg.clone(), cb.clone())); }
        for (p, m, s) in cases { println!("vfy {} {} {} {}", hex(&p), if m.is_empty() { "-".into() } else { hex(&m) }, hex(&s), pkv(&p, &m, &s)); }
        prev_pk = Some(pkb);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let layer = args.get(1).map(String::as_str).unwrap_or("fp");
    let count: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(200);
    let seed: u64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1);
    let mut rng = ChaCha20Rng::seed_from_u64(seed);
    match layer {
        "fp" => fp(count, &mut rng),
        "fp2" => fp2(count, &mut rng),
        "ec" => ec(count, &mut rng),
        "ecb" => ecb(count, &mut rng),
        "pair" => pair(count, &mut rng),
        "theta" => theta(count, &mut rng),
        "verify" => vfy(count, &mut rng),
        other => if !mp_layer::run(other, count, &mut rng) && !quat_layer::run(other, count, &mut rng) { eprintln!("unknown layer {other}"); std::process::exit(2) }
    }
}
