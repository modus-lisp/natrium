//! The signing side above `mp`: sqisign-rs 0.6.1 `quat` (ideals, lattice
//! reduction, sampling, Qlapoty), `id2iso`, and `sqisign` (keygen, sign, the
//! secret-key encoding). Ibz fields print as `BOUND:HEX` (see mp_layer.rs);
//! an element is `denom c0 c1 c2 c3`, an ideal `x y norm`, a lattice `denom`
//! then the 16 basis entries row-major, a 2x2 matrix its 4 entries row-major.
use rand_chacha::ChaCha20Rng;
use rand_core::{RngCore, SeedableRng};
use sqisign_rs::id2iso;
use sqisign_rs::mp::{Ibz, Rng, ShakeRng, SplitRng};
use sqisign_rs::quat::lll::applications::{bound_parallelogram, reduce_basis};
use sqisign_rs::quat::lll::dim4::dual_reduce_ideal;
use sqisign_rs::quat::lll::lehmer::{dim2_short_basis, dim2_sumofsquares};
use sqisign_rs::quat::stdorder::represent_integer;
use sqisign_rs::quat::{integers::cornacchia_prime, qlapoty, Mat2x2, QuatAlgElem, QuatIdeal, QuatLattice, Vec2};
use sqisign_verify::ec::{EcBasis, EcCurve};
use sqisign_verify::{Level1, P324_3};

const N: usize = 30;
type Z = Ibz<N>;

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }
fn nl(b: i32) -> usize { ((b + 63) / 64) as usize }
fn zh(x: &Z) -> String {
    let b = x.get_bound();
    let mut bytes = vec![0u8; 8 * nl(b)];
    if x.is_positive() { x.to_le_bytes(&mut bytes); } else {
        // two's complement of |x| (to_le_bytes asserts a non-negative value in debug builds)
        x.neg().with_bound(b + 1).to_le_bytes(&mut bytes);
        let mut carry = 1u16;
        for v in bytes.iter_mut() { let t = (!*v) as u16 + carry; *v = t as u8; carry = t >> 8; }
    }
    bytes.reverse();
    format!("{:x}:{}", b, hex(&bytes))
}
fn eh(e: &QuatAlgElem<N>) -> String {
    format!("{} {} {} {} {}", zh(&e.denom), zh(&e.coord.0[0]), zh(&e.coord.0[1]), zh(&e.coord.0[2]), zh(&e.coord.0[3]))
}
fn ih(i: &QuatIdeal<N>) -> String { format!("{} {} {}", zh(&i.x), zh(&i.y), zh(&i.norm)) }
fn lh(l: &QuatLattice<N>) -> String {
    let mut s = zh(&l.denom);
    for r in 0..4 { for c in 0..4 { s.push(' '); s.push_str(&zh(&l.basis.0[r][c])); } }
    s
}
fn m2h(m: &Mat2x2<N>) -> String { format!("{} {} {} {}", zh(&m.0[0][0]), zh(&m.0[0][1]), zh(&m.0[1][0]), zh(&m.0[1][1])) }

type F2 = sqisign_verify::Fp2<Level1>;
fn f2hex(x: &F2) -> String { hex(x.encode().as_ref()) }
fn chex(e: &EcCurve<P324_3>) -> String { format!("{}{}", f2hex(&e.a), f2hex(&e.c)) }
fn phex(p: &sqisign_verify::ec::EcPoint<P324_3>) -> String { format!("{}{}", f2hex(&p.x), f2hex(&p.z)) }
fn bhex(b: &EcBasis<P324_3>) -> String { format!("{}{}{}", phex(&b.p), phex(&b.q), phex(&b.pmq)) }

fn seed(rng: &mut ChaCha20Rng) -> Vec<u8> { let mut s = vec![0u8; 48]; rng.fill_bytes(&mut s); s }
fn split(seed: &[u8]) -> SplitRng<ShakeRng, ShakeRng> {
    SplitRng { domain: ShakeRng::new(seed, b"key"), default: ShakeRng::new(seed, b"def") }
}
fn after(r: &mut SplitRng<ShakeRng, ShakeRng>) -> String {
    let mut a = [0u8; 16];
    let mut b = [0u8; 16];
    r.fill(&mut a);
    r.fill_default(&mut b);
    format!("{} {}", hex(&a), hex(&b))
}
fn below(rng: &mut ChaCha20Rng, n: u32) -> u32 { if n == 0 { 0 } else { rng.next_u32() % n } }
fn mag(rng: &mut ChaCha20Rng, bits: u32) -> Z {
    let len = bits.div_ceil(8) as usize;
    let mut v = vec![0u8; len];
    rng.fill_bytes(&mut v);
    if bits % 8 != 0 && len > 0 { v[len - 1] &= (1u8 << (bits % 8)) - 1; }
    Z::from_le_bytes(&v)
}

/// A key-generation-like ideal: prime norm D_mix, then a small equivalent prime-norm ideal.
fn keygen_ideal(p: &sqisign_rs::sqisign::Params<N>, r: &mut SplitRng<ShakeRng, ShakeRng>) -> (QuatIdeal<N>, QuatIdeal<N>, QuatAlgElem<N>) {
    loop {
        let Some(i) = QuatIdeal::random_given_prime_norm(&p.sec_degree, &p.alg, r) else { continue };
        let Some((g, e)) = i.small_equivalent_coprime(Some(&Z::zero()), &p.alg, r) else { continue };
        return (i, e, g);
    }
}

fn quat(count: usize, rng: &mut ChaCha20Rng) {
    let p = sqisign_rs::sqisign::level1();
    let alg = &p.alg;
    for i in 0..count {
        let s = seed(rng);
        let mut r = split(&s);
        let ideal = QuatIdeal::random_given_prime_norm(&p.sec_degree, alg, &mut r).unwrap();
        println!("q-rpn {} {} {}", hex(&s), ih(&ideal), after(&mut r));
        let red = reduce_basis(&ideal, alg);
        println!("q-red {} {}", ih(&ideal), lh(&red));
        // equivalent coprime ideals: prime (Some(0)), odd (Some(2)), coprime to a number, None
        let s2 = seed(rng);
        let mut r2 = split(&s2);
        let choice = i % 4;
        let cop: Option<Z> = match choice { 0 => Some(Z::zero()), 1 => Some(Z::two()), 2 => Some(Z::set(3 * 5 * 7 * 11 * 13, 32)), _ => None };
        let res = ideal.small_equivalent_coprime(cop.as_ref(), alg, &mut r2);
        let (gen, equiv) = res.unwrap();
        println!("q-sec {} {} {} {} {} {}", hex(&s2), ih(&ideal), choice, eh(&gen), ih(&equiv), after(&mut r2));
        // a second equivalent ideal for products / intersections
        let s3 = seed(rng);
        let mut r3 = split(&s3);
        let (_, equiv2, gen2) = keygen_ideal(&p, &mut r3);
        let red2 = reduce_basis(&equiv2, alg);
        println!("q-red {} {}", ih(&equiv2), lh(&red2));
        if !equiv.norm.gcd(&equiv2.norm).is_one() || equiv.norm.is_even() { continue; }
        println!("q-int {} {} {}", ih(&equiv), ih(&equiv2), ih(&QuatIdeal::intersect_o0(&equiv, &equiv2, None)));
        let lat = QuatIdeal::mul_o0(&equiv, &equiv2);
        println!("q-mul {} {} {}", ih(&equiv), ih(&equiv2), lh(&lat));
        let (dred, gd, ainv) = dual_reduce_ideal(&lat, alg);
        let mut ah = String::new();
        for r in 0..4 { for c in 0..4 { ah.push(' '); ah.push_str(&zh(&ainv.0[r][c])); } }
        println!("q-dual {} {} {} {} {} {}{}", lh(&lat), lh(&dred), zh(&gd[0]), zh(&gd[1]), zh(&gd[2]), zh(&gd[3]), ah);
        // the ball must hold lattice points: radius above sqrt(p) (the protocol uses 2^195)
        let e = 180 + below(rng, 30);
        let mut radius = Z::one().mul_2exp(e).sub(&Z::one());
        radius.set_bound(e as i32 + 1);
        match bound_parallelogram(&lat, &radius.mul_2exp(1), alg) {
            None => println!("q-bp {} {} none", lh(&lat), zh(&radius)),
            Some((bx, u)) => {
                let mut uh = String::new();
                for r in 0..4 { for c in 0..4 { uh.push(' '); uh.push_str(&zh(&u.0[r][c])); } }
                println!("q-bp {} {} {} {} {} {}{}", lh(&lat), zh(&radius), zh(&bx.0[0]), zh(&bx.0[1]), zh(&bx.0[2]), zh(&bx.0[3]), uh);
            }
        }
        let s4 = seed(rng);
        let mut r4 = split(&s4);
        match lat.sample_from_ball(&radius, alg, &mut r4) {
            None => println!("q-ball {} {} {} none none none none none none {}", hex(&s4), lh(&lat), zh(&radius), after(&mut r4)),
            Some((el, n)) => println!("q-ball {} {} {} {} {} {}", hex(&s4), lh(&lat), zh(&radius), eh(&el), zh(&n), after(&mut r4)),
        }
        // RepresentInteger and RandomIdealGivenNorm on response-like norms
        let s5 = seed(rng);
        let mut r5 = split(&s5);
        let mut norm = Z::one().mul_2exp(196).sub(&mag(rng, 190));
        if norm.is_even() { norm = norm.sub(&Z::one()); }
        norm.set_bound(197);
        let nt = alg.prime_cofactor.mul(&norm);
        match represent_integer(&nt, alg, &mut r5) {
            None => println!("q-ri {} {} none none none none none {}", hex(&s5), zh(&nt), after(&mut r5)),
            Some(g) => println!("q-ri {} {} {} {}", hex(&s5), zh(&nt), eh(&g), after(&mut r5)),
        }
        let s6 = seed(rng);
        let mut r6 = split(&s6);
        let shift = gen2.conj();
        match QuatIdeal::random_given_arbitrary_odd_norm(&norm, &shift, alg, &mut r6) {
            None => println!("q-rgn {} {} {} none none none none none none none none {}", hex(&s6), zh(&norm), eh(&shift), after(&mut r6)),
            Some((id, sp)) => {
                println!("q-rgn {} {} {} {} {} {}", hex(&s6), zh(&norm), eh(&shift), ih(&id), eh(&sp), after(&mut r6));
                if id.norm.gcd(&equiv2.norm).is_one() {
                    println!("q-ints {} {} {} {}", ih(&id), ih(&equiv2), eh(&sp), ih(&QuatIdeal::intersect_o0(&id, &equiv2, Some(&sp))));
                }
            }
        }
        // Cornacchia on primes 1 mod 4 of several sizes, and a 2x2 Lagrange reduction
        let bits = [8u32, 40, 100, 160, 200, 330][i % 6];
        let mut sr = ShakeRng::new(&s, b"gen");
        let pr = loop {
            let mut c = mag(rng, bits - 1).add(&Z::one().mul_2exp(bits - 1)).with_bound(bits as i32 + 1);
            let r4 = (c.get() & 3) as i32;
            c = c.add(&Z::set(((5 - r4) & 3) as i64, 4)).with_bound(bits as i32 + 2);
            if c.probab_prime(30, &mut sr) { break c; }
        };
        match cornacchia_prime(&pr) {
            None => println!("q-corn {} none none", zh(&pr)),
            Some((x, y)) => println!("q-corn {} {} {}", zh(&pr), zh(&x), zh(&y)),
        }
        if let Some(root) = Z::sqrt_m1_mod_verified(&pr) {
            let (x, y) = dim2_sumofsquares(&pr, &root);
            println!("q-sos {} {} {} {}", zh(&pr), zh(&root), zh(&x), zh(&y));
        }
        // a rank-2 HNF basis [[c, n4div], [g, 0]] column-swapped, as Qlapoty builds it
        let n = equiv.norm;
        let n4 = n.mul_2exp(2);
        let a = gen.coord.0[0].mul(&Z::set(2, 3)).add(&Z::one());
        let b = gen.coord.0[1];
        let g = a.gcd(&n4);
        let (n4div, _) = n4.div(&g);
        let (c0, _) = a.div(&g);
        if let Some(c) = c0.invmod(&n4div) {
            let c = c.mul(&b).neg().modulo(&n4div);
            let m = Mat2x2([[n4div, c], [Z::zero(), g]]);
            let db = n.get_bound() + 2;
            println!("q-d2 {} {:x} {}", m2h(&m), db, m2h(&dim2_short_basis(&m, db)));
        }
    }
}

fn qlap(count: usize, rng: &mut ChaCha20Rng) {
    let p = sqisign_rs::sqisign::level1();
    let alg = &p.alg;
    for i in 0..count {
        let s = seed(rng);
        let mut r = split(&s);
        let (big, small, _) = keygen_ideal(&p, &mut r);
        let ideal = if i % 3 == 2 { big } else { small };
        let s2 = seed(rng);
        let mut r2 = split(&s2);
        let (g, eq, red) = ideal.shortest_equivalent(alg, &mut r2);
        println!("ql-short {} {} {} {} {} {}", hex(&s2), ih(&ideal), eh(&g), eh(&eq), ih(&red), after(&mut r2));
        let s3 = seed(rng);
        let mut r3 = split(&s3);
        match qlapoty::qlapoty(&ideal, alg, &mut r3) {
            None => println!("ql-qlap {} {} none none none none none none none none none none none {}", hex(&s3), ih(&ideal), after(&mut r3)),
            Some((b1, d1, th)) => println!("ql-qlap {} {} {} {} {} {}", hex(&s3), ih(&ideal), eh(&b1), zh(&d1), eh(&th), after(&mut r3)),
        }
    }
}

fn i2i(count: usize, rng: &mut ChaCha20Rng) {
    let p = sqisign_rs::sqisign::level1();
    let alg = &p.alg;
    let act = &p.act;
    for i in 0..count {
        // KernelToIdeal on challenge-like vectors (1, s) through a random matrix mod 2^128
        let m = Mat2x2([[mag(rng, 128), mag(rng, 128)], [mag(rng, 128), mag(rng, 128)]]);
        let v = m.eval(&Vec2([Z::set(1, 2), mag(rng, 128).with_bound(129)]));
        match id2iso::kernel_dlogs_to_ideal_even(&v, 128, alg, act) {
            None => println!("i2-ker {} {} none none none none none none none none", zh(&v.0[0]), zh(&v.0[1])),
            Some((id, sp)) => println!("i2-ker {} {} {} {}", zh(&v.0[0]), zh(&v.0[1]), ih(&id), eh(&sp)),
        }
        let s = seed(rng);
        let mut r = split(&s);
        let (_, ideal, gen) = keygen_ideal(&p, &mut r);
        let th = gen.scalar_mul(&Z::set(1 + 2 * (i as i64 % 5), 8));
        let f = [324u32, 198, 130][i % 3];
        println!("i2-act {} {:x} {}", eh(&th), f, m2h(&id2iso::endomorphism_action_matrix(&th, f, alg, act)));
        let s2 = seed(rng);
        let mut r2 = split(&s2);
        match id2iso::ideal_to_isogeny_qlapoty::<P324_3, N>(&ideal, alg, act, &mut r2, &mut id2iso::Id2IsoStats::default()) {
            None => println!("i2-iso {} {} none none none none none none none none {}", hex(&s2), ih(&ideal), after(&mut r2)),
            Some(o) => println!("i2-iso {} {} {} {} {} {} {}", hex(&s2), ih(&ideal), chex(&o.codomain), bhex(&o.basis), eh(&o.beta1), zh(&o.d1), after(&mut r2)),
        }
    }
}

fn keygen(count: usize, rng: &mut ChaCha20Rng) {
    for i in 0..count {
        let mut s = [0u8; 32];
        match i { 0 => s = [0x42; 32], 1 => {} , _ => rng.fill_bytes(&mut s) }
        let mut cr = ChaCha20Rng::from_seed(s);
        let (pk, sk) = sqisign_rs::generate::<Level1>(&mut cr);
        println!("kg {} {} {}", hex(&s), hex(&pk.to_bytes()), hex(&sk.to_bytes()));
    }
}

fn sign(count: usize, rng: &mut ChaCha20Rng) {
    for i in 0..count {
        let mut s = [0u8; 32];
        rng.fill_bytes(&mut s);
        let mut cr = ChaCha20Rng::from_seed(s);
        let (pk, sk0) = sqisign_rs::generate::<Level1>(&mut cr);
        let skb = sk0.to_bytes();
        let sk = sqisign_rs::SigningKey::<Level1>::from_bytes(&skb).unwrap();
        let mut msg = vec![0u8; (i * 13) % 80];
        rng.fill_bytes(&mut msg);
        let mut s2 = [0u8; 32];
        rng.fill_bytes(&mut s2);
        let mut sr = ChaCha20Rng::from_seed(s2);
        // Scruple's sign_message: up to 4 attempts on one rng
        let mut out = None;
        for _ in 0..4 { if let Ok(sig) = sk.sign(&msg, &mut sr) { out = Some(sig); break; } }
        let sig = out.unwrap();
        let full = sig.to_bytes().to_vec();
        let comp = sig.compress().to_bytes().to_vec();
        let ok = pk.verify_compressed(&msg, &sig.compress()).is_ok();
        println!("sg {} {} {} {} {} {}", hex(&skb), if msg.is_empty() { "-".into() } else { hex(&msg) }, hex(&s2), hex(&full), hex(&comp), if ok { "01" } else { "00" });
    }
}

/// Lines `pkhex msghex sighex` on stdin (compressed signatures): print 01 / 00 each.
fn check() {
    use std::io::BufRead;
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split(' ').collect();
        if f.len() < 3 { continue; }
        let unhex = |s: &str| -> Vec<u8> { if s == "-" { vec![] } else { (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect() } };
        let ok = (|| {
            let pk = sqisign_rs::PublicKey::<Level1>::from_bytes(&unhex(f[0])).ok()?;
            let sig = sqisign_rs::CompressedSignature::<Level1>::from_bytes(&unhex(f[2])).ok()?;
            pk.verify_compressed(&unhex(f[1]), &sig).ok()
        })().is_some();
        println!("{}", if ok { "01" } else { "00" });
    }
}


fn params() {
    let p = sqisign_rs::sqisign::level1();
    let a = &p.alg;
    let c = &a.lll;
    println!("prm-alg {} {} {} {:x} {:x} {:x} {:x} {:x} {:x} {}", zh(&a.p), zh(&a.sqrt_p), zh(&a.prime_cofactor), a.p_bits, a.sqrt_p_bits,
        a.lambda, a.primality_num_iter, a.equiv_bound_coeff, a.qlapoty_used_power_of_two, zh(&p.sec_degree));
    println!("prm-lll {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}", c.lambda, c.prime_bits, c.sqrt_p_bits, c.norm,
        c.gap_pub, c.u_bits, c.p_bits, c.head, c.l_bits, c.d_shift, c.e_bits, c.block_u_bits, c.lg_outer_its, c.gram_tot_bits,
        c.gram_work_bits, c.nr_rounds, c.tours, c.hnf_bits, c.ainv_bits, c.basis_bits, c.gram_bits, c.gram_shift, c.gram_out_bits);
    println!("prm-lg {}", (0..40).map(|r| c.lg_outer_its_for_round(r).to_string()).collect::<Vec<_>>().join(" "));
    println!("prm-o0 {}", lh(&a.o0));
    let act = &p.act;
    println!("prm-act {} {} {} {} {}", m2h(&act.action_i), m2h(&act.action_j), m2h(&act.action_gen2), m2h(&act.action_gen3), m2h(&act.action_gen4));
}

fn small_z(rng: &mut ChaCha20Rng, bits: u32) -> Z { let k = 1 + below(rng, bits); let v = mag(rng, k); if below(rng, 2) == 1 { v.neg() } else { v } }
fn rand_elem(rng: &mut ChaCha20Rng, bits: u32) -> QuatAlgElem<N> {
    let d = { let k = 1 + below(rng, 12); mag(rng, k) }.add(&Z::one());
    let d = if below(rng, 5) == 0 { d.neg() } else { d };
    QuatAlgElem { denom: d, coord: sqisign_rs::quat::Vec4([small_z(rng, bits), small_z(rng, bits), small_z(rng, bits), small_z(rng, bits)]) }
}

fn qalg(count: usize, rng: &mut ChaCha20Rng) {
    let p = sqisign_rs::sqisign::level1();
    let alg = &p.alg;
    for i in 0..count {
        let a = rand_elem(rng, 200);
        let b = rand_elem(rng, if i % 2 == 0 { 30 } else { 200 });
        let (na, da) = a.norm(alg);
        let mut nz = a; nz.normalize();
        let (ea, eb) = QuatAlgElem::equal_denom(&a, &b);
        println!("qa-el {} {} {} {} {} {} {} {} {} {} {} {}", eh(&a), eh(&b), eh(&a.add(&b)), eh(&a.sub(&b)), eh(&a.mul(&b, alg)),
            zh(&na), zh(&da), eh(&nz), eh(&a.conj()), eh(&ea), eh(&eb), if a.equals(&b) { "1" } else { "0" });
        // gaussian integers
        let g1 = Vec2([small_z(rng, 150), small_z(rng, 150)]);
        let g2 = Vec2([small_z(rng, 80), small_z(rng, 80)]);
        let gm = g1.gaussian_mul(&g2);
        let (q, r) = if g2.is_zero() { (Vec2::zero(), Vec2::zero()) } else { g1.gaussian_euclidean_division(&g2) };
        let gg = g1.gaussian_gcd(&g2);
        println!("qa-gauss {} {} {} {} {} {} {} {} {} {} {}", zh(&g1.0[0]), zh(&g1.0[1]), zh(&g2.0[0]), zh(&g2.0[1]), zh(&gm.0[0]), zh(&gm.0[1]),
            zh(&q.0[0]), zh(&q.0[1]), zh(&r.0[0]), zh(&r.0[1]), format!("{} {}", zh(&gg.0[0]), zh(&gg.0[1])));
        let x = small_z(rng, 300); let y = small_z(rng, 120);
        if !y.is_zero() { println!("qa-rdiv {} {} {}", zh(&x), zh(&y), zh(&sqisign_rs::quat::dim2::rounded_div(&x, &y))); }
        // 2x2 matrices modulo powers of two
        let e = 10 + below(rng, 200);
        let m2e = Z::one().mul_2exp(e);
        let m = Mat2x2([[mag(rng, e), mag(rng, e)], [mag(rng, e), mag(rng, e)]]);
        let n = Mat2x2([[small_z(rng, 250), small_z(rng, 250)], [small_z(rng, 250), small_z(rng, 250)]]);
        let (inv, ok) = m.inv_mod(&m2e);
        let mut mn = m; mn.normalize(e);
        let (det, adj) = n.inv_with_det_as_denom();
        println!("qa-m2 {:x} {} {} {} {} {} {} {} {} {}", e, m2h(&m), m2h(&n), m2h(&m.mul_mod(&n, &m2e)), m2h(&inv), if ok { "1" } else { "0" },
            m2h(&mn), m2h(&m.mul(&n)), zh(&det), adj.map(|a| m2h(&a)).unwrap_or("none none none none".into()));
        // O0: coordinates, reduction mod m O0, primitive form, membership
        let o = QuatAlgElem { denom: Z::set(2, 3), coord: sqisign_rs::quat::Vec4([small_z(rng, 200), small_z(rng, 200), Z::zero(), Z::zero()]) };
        let mut o = o; o.coord.0[2] = small_z(rng, 200);
        let par = o.coord.0[2].is_odd();
        o.coord.0[1] = o.coord.0[1].mul(&Z::two()).add(&Z::set(par as i64, 2));
        o.coord.0[3] = small_z(rng, 200).mul(&Z::two()).add(&Z::set(par as i64 ^ 1, 2));
        o.coord.0[0] = o.coord.0[0].mul(&Z::two()).add(&o.coord.0[3]).sub(&Z::set((par as i64 ^ 1) * 2, 3));
        let (ok, coords) = alg.o0.contains(&o);
        if ok {
            let m = { let k = 20 + below(rng, 200); mag(rng, k) }.add(&Z::one());
            let (prim, content) = o.make_primitive(&alg.o0);
            let ob = o.to_o0_basis();
            println!("qa-o0 {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}", eh(&o), zh(&coords.0[0]), zh(&coords.0[1]), zh(&coords.0[2]), zh(&coords.0[3]),
                zh(&prim.0[0]), zh(&prim.0[1]), zh(&prim.0[2]), zh(&prim.0[3]), zh(&content),
                format!("{} {} {} {}", zh(&ob.0[0]), zh(&ob.0[1]), zh(&ob.0[2]), zh(&ob.0[3])), zh(&m), eh(&o.mod_o0(&m, alg)), lh(&alg.o0.reduce_denom()), {
                    let g = alg.o0.gram(alg); let mut s = String::new(); for r in 0..4 { for c in 0..4 { if !s.is_empty() { s.push(' '); } s.push_str(&zh(&g.0[r][c])); } } s });
            // ideals from generators: odd, power of two, inert
            let odd = { let k = 30 + below(rng, 150); mag(rng, k) }.mul_2exp(1).add(&Z::one());
            let (id, sp) = QuatIdeal::create_o0_odd(&o, &odd, alg);
            println!("qa-odd {} {} {} {}", eh(&o), zh(&odd), ih(&id), eh(&sp));
            let e2 = 1 + below(rng, 200);
            let pw = Z::one().mul_2exp(e2);
            match QuatIdeal::create_o0_pow_two(&o, &pw, alg) {
                None => println!("qa-pow2 {} {} none none none", eh(&o), zh(&pw)),
                Some(id) => println!("qa-pow2 {} {} {}", eh(&o), zh(&pw), ih(&id)),
            }
            let mixed = odd.mul(&Z::one().mul_2exp(below(rng, 60)));
            let (id, inert) = QuatIdeal::create_o0_inert(&o, &mixed, alg);
            println!("qa-inert {} {} {} {}", eh(&o), zh(&mixed), ih(&id), if inert { "1" } else { "0" });
        }
    }
}


pub fn run(layer: &str, count: usize, rng: &mut ChaCha20Rng) -> bool {
    match layer {
        "quat" => quat(count, rng),
        "qlap" => qlap(count, rng),
        "id2iso" => i2i(count, rng),
        "keygen" => keygen(count, rng),
        "sign" => sign(count, rng),
        "check" => check(),
        "params" => params(),
        "qalg" => qalg(count, rng),
        _ => return false,
    }
    true
}
