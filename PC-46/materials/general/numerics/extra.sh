#!/bin/sh
# (1) the slip of the TS2 bodies for small M; (2) the same program with the Kerr exterior, against the published star with a/M = 0.3, M = 0.1
for e in 0.0001 0.001 0.004; do python3 solve.py e$e 0 -0.6 0.16 - $e 01; done
python3 solve.py kerr 0 -0.3 0 - 0.001,0.003,0.01,0.03,0.06,0.1 01234
for f in raw/e0*.txt raw/kerr_26*.txt; do python3 export.py $f extra/$(basename $f) 1; done; rm raw/e0*.txt raw/kerr*.txt
python3 check.py extra/*.txt > logs/extra_check.txt
