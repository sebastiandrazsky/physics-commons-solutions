# usage: sh runall.sh mu j     (needs a machine whose long double is IEEE quadruple precision, e.g. aarch64 Linux)
set -e
mu=$1; j=$2
python3 run.py $mu $j 3,5,7 > run_mu${mu}_j${j}.out
for r in 14_4_5 18_6_7 22_7_9; do python3 export.py stars/raw_mu${mu}_j${j}_$r.txt stars/star_mu${mu}_j${j}_$r.txt; done
(for r in 14_4_5 18_6_7 22_7_9; do python3 check4d.py stars/star_mu${mu}_j${j}_$r.txt; done) > check_mu${mu}_j${j}.out
