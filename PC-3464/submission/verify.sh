#!/bin/bash
# Runs every computer-assisted step of proof.md and prints PASS or FAIL per step, then known-bad controls (each must be rejected).
#   ./verify.sh          everything (about 10 to 30 minutes, at most two processes at a time)
#   ./verify.sh quick    the grid certificate of the field equations only on one of its 27 w-slices per prime; no coverage control: a test, not a proof
# Needs a C++17 compiler (clang++ or g++) and Python 3 with python-flint 0.9 (pip install python-flint).
# PY is the Python program (default python3). RUN is an optional command placed before every Python call, for example a container wrapper.
# Logs: logs/*.log. Exit code 0 only if every line says PASS.
cd "$(dirname "$0")" || exit 2
HERE=$(pwd); MODE=${1:-full}; export PYTHONDONTWRITEBYTECODE=1
PY=${PY:-python3}; py() { (cd "$HERE/src/$SUB" && $RUN env PYTHONDONTWRITEBYTECODE=1 $ENVV $PY "$@"); }
SUB=""; ENVV=""; NFAIL=0; NSTEP=0; mkdir -p logs build
say() { printf '%-5s %-28s %5ss  %s\n' "$1" "$2" "$3" "$4"; [ "$1" = PASS ] || NFAIL=$((NFAIL+1)); NSTEP=$((NSTEP+1)); }
# step NAME TEXT CMD... : PASS iff exit code 0, a line RESULT ... PASS (or DONE marker) is present and no FAIL
step() { local n=$1 t=$2; shift 2; local s=$SECONDS; "$@" > "logs/$n.log" 2>&1; local e=$?; if [ $e -eq 0 ] && grep -Eq 'RESULT.*PASS|^OK' "logs/$n.log" && ! grep -q 'FAIL' "logs/$n.log"; then say PASS "$n" $((SECONDS-s)) "$t"; else say FAIL "$n" $((SECONDS-s)) "$t"; fi; }
# bad NAME TEXT CMD... : PASS iff the program ran and rejected the falsified input
bad() { local n=bad_$1 t=$2; shift 2; local s=$SECONDS; "$@" > "logs/$n.log" 2>&1; local e=$?; if [ $e -ne 0 ] && grep -Eq 'RESULT.*FAIL' "logs/$n.log"; then say PASS "$n" $((SECONDS-s)) "rejected: $t"; else say FAIL "$n" $((SECONDS-s)) "NOT rejected: $t"; fi; }
hash_() { local h; h=$( (shasum -a 256 "$1" 2>/dev/null || sha256sum "$1") | cut -d' ' -f1); echo "$h"; [ "$h" = "$2" ] && echo "RESULT PASS"; }
derive_() { SUB=field; py derive.py; local e=$?; SUB=""; [ $e -eq 0 ] && echo "RESULT PASS"; }
build_() { local o="-O3 -std=c++17"; $CXX $o -mcpu=native -o build/certify src/field/certify.cpp 2>/dev/null || $CXX $o -march=native -o build/certify src/field/certify.cpp 2>/dev/null || $CXX $o -o build/certify src/field/certify.cpp || return 1; $CXX $o -o build/brute src/field/brute.cpp && echo "RESULT PASS"; }
bounds_() { ./build/certify bounds && echo "RESULT PASS"; }
CXX=${CXX:-$(command -v clang++ || command -v g++)}
echo "== steps"
step data            "sha256 of data/polys2.txt (the solution)" hash_ data/polys2.txt a46581ad67a96b2cebc160514af7e773f573bae55159e28abd5b186c4b3b98c0
step field_build     "compile the grid certificate" build_
step field_derive    "Section 2.2: auxiliary polynomials (not trusted later)" derive_
step field_bounds    "Section 2.4: degrees, height < product of the two primes" bounds_
if [ "$MODE" = quick ]; then A=(4 5); NOTE="ONE SLICE ONLY (quick mode), not a proof"; else A=(0 99); NOTE="27 polynomials vanish on the full grid"; fi
S=$SECONDS; ./build/certify run 0 ${A[0]} ${A[1]} 1 > logs/field_p0.log 2>&1 & P0=$!
./build/certify run 1 ${A[0]} ${A[1]} 1 > logs/field_p1.log 2>&1 & P1=$!
wait $P0; E0=$?; wait $P1; E1=$?
for i in 0 1; do e=$([ $i = 0 ] && echo $E0 || echo $E1); if [ "$e" = 0 ] && grep -q 'RESULT.*PASS' logs/field_p$i.log; then say PASS field_p$i $((SECONDS-S)) "Section 2: prime $i, $NOTE"; else say FAIL field_p$i $((SECONDS-S)) "Section 2: prime $i"; fi; done
step field_brute     "cross-check of Section 2 against the 5D tensors at random points" ./build/brute
step boundary        "Section 1.3, Appendix A: closed forms and values on the edges" py boundary.py
step closed_quick    "Appendix A: complete closed form at a random point mod 2^127-1" py closed_quick.py
step positivity      "Section 3.1, 3.4: identities for P>0 and for q=b=0" py positivity.py
step n3T             "Section 3.2: dT(nu) != 0 (Bernstein certificate)" py n3T.py
step charges         "Section 4: M, Q, J_S1, J_S2 from the metric at infinity" py charges.py
step horizon         "Section 4.3: surface gravity and area at random points mod 2^127-1" py horizon.py
step jacobian        "Section 4.4, 4.5: independence of the five charges; two rings with equal charges" py jacobian.py
step limitC          "Section 5.3: branch C is a limit of the family" py limitC.py
step branchC         "Section 5.3: axes, horizon, sign, charges of branch C" py branchC.py
step nearhor_A       "Section 5.4: near-horizon geometry and area law, branch A" py nearhor.py A
step nearhor_B       "Section 5.4: near-horizon geometry and area law, branch B" py nearhor.py B
step nearhor_C       "Section 5.4: near-horizon geometry and area law, branch C" py nearhor.py C
step extremal_charges "Section 5.5: extremal Jacobians; ring pairs with equal J_S1, J_S2, Q, D" py extremal_charges.py
step thinlimit       "Section 5.6: thin-ring limits of branches A and B" py thinlimit.py
step special_st      "Section 6.1: m=0 is the Suzuki-Tomizawa ring" py special_st.py
step special_ps      "Section 6.2: m=b=0 is the Pomeransky-Sen'kov ring" py special_ps.py
step special_dip     "Section 6.3: q=b=0 is Emparan's dipole ring" py special_dip.py
step special_c       "Section 6.4: extremal PS ring and supersymmetric ring from C" py special_c.py
step sample          "sanity check of the inequalities at random rational points" py sample.py
echo "== controls (falsified input; PASS means that it was rejected)"
bad field_cs    "wrong sign of the Chern-Simons term" ./build/certify bad 0 5 6 -1
for c in "0 700" "1 2000" "4 9000" "6 500" "7 1800" "9 40000"; do bad "field_${c/ /_}" "1 added to one coefficient (polynomial, term) = ($c)" ./build/certify bad 0 5 6 1 $c; done
ctl() { ENVV=$2; bad "$1" "$3 ($2)" py ${@:4}; ENVV=""; }
ctl boundary_X      BADPOLY=X:700       "1 added to a coefficient of X" boundary.py
ctl boundary_Npp    BADPOLY=Npp:2000    "1 added to a coefficient of Npp" boundary.py
ctl limitC_ntt      BADPOLY=ntt:40000   "1 added to a coefficient of ntt" limitC.py
ctl limitC_tab      BADTAB=X            "1 added to X in metric_C.txt" limitC.py
ctl branchC_tab     BADTAB=ntt          "1 added to ntt in metric_C.txt" branchC.py
ctl nearhor_tab     BADTAB=M12          "1 added to M12 in nearhorizon_C.txt" nearhor.py C
ctl positivity_Q1   BAD=Q1              "printed formula for Q1 changed" positivity.py
ctl n3T_nut         BAD=nut              "printed formula for nu^t changed" n3T.py
ctl charges_Kc      BAD=Kc              "printed formula for the charges changed" charges.py
ctl horizon_kap2    BAD=kap2            "printed formula for the surface gravity changed" horizon.py
ctl horizon_alt     BAD=alt             "printed definition of alpha_t changed" horizon.py
ctl nearhor_Far     BAD=Far             "printed area law changed" nearhor.py C
ctl special_st      "ST_PRINTED=1 STOP=1" "sign of h_5 as printed in arXiv:2407.18142v3, (47)" special_st.py
if [ "$MODE" != quick ]; then step coverage "each printed formula changed by 1 in turn: every change is detected" py coverage.py 2; fi
echo "== $NSTEP lines, $NFAIL FAIL, $SECONDS s, mode $MODE"
if [ $NFAIL -eq 0 ]; then if [ "$MODE" = quick ]; then echo "ALL PASS (quick mode, not a proof)"; else echo "ALL PASS"; fi; else echo "SOME STEPS FAILED"; exit 1; fi
