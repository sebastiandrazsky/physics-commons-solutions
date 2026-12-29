#!/bin/sh
# all bodies, one after the other, then the tests.  Needs numpy, scipy, mpmath, python-flint and a system whose long double is IEEE quadruple (aarch64 Linux)
python3 closed.py > logs/closed.txt
python3 solve.py ts2 0 -0.6 0.16 - 0.001,0.003,0.01,0.02 0123 > logs/solve_ts2.txt
python3 solve.py q0 0.3 0 0 - 0.001,0.003,0.01,0.03,0.06,0.1 01234 > logs/solve_q0.txt
python3 solve.py q015 0.3 0 0.15 + 0.001,0.003,0.01,0.03,0.05 01234 > logs/solve_q015.txt
for f in raw/*.txt; do python3 export.py $f stars/$(basename $f) 1; done
python3 check.py > logs/check.txt
python3 table.py; sh extra.sh > logs/extra.txt
