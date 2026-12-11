#!/bin/sh
# Rewrite the SQIsign vectors from the reference Rust crates (offline; needs a
# cargo registry that already holds sqisign-rs / sqisign-verify 0.6.1).
set -e
here=$(cd "$(dirname "$0")" && pwd)
(cd "$here/../sqisign-oracle" && cargo build --offline --release -q)
o="$here/../sqisign-oracle/target/release/sqisign-oracle"
"$o" fp 100 1 > "$here/fp.txt"
"$o" fp2 100 2 > "$here/fp2.txt"
"$o" ec 60 3 > "$here/ec.txt"
"$o" ecb 24 4 > "$here/ecb.txt"
"$o" pair 40 5 > "$here/pair.txt"
"$o" theta 12 6 > "$here/theta.txt"
"$o" verify 10 7 > "$here/verify.txt"
"$o" rng 30 8 > "$here/rng.txt"
"$o" mpct 300 9 > "$here/mpct.txt"
"$o" mp 300 10 > "$here/mp.txt"
"$o" mpnt 40 11 > "$here/mpnt.txt"
"$o" params 1 1 > "$here/params.txt"
"$o" qalg 40 17 > "$here/qalg.txt"
"$o" quat 60 12 > "$here/quat.txt"
"$o" qlap 12 13 > "$here/qlap.txt"
"$o" id2iso 6 14 > "$here/id2iso.txt"
"$o" keygen 12 15 > "$here/keygen.txt"
"$o" sign 6 16 > "$here/sign.txt"
