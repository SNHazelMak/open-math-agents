# D-lowerbound-data — round 5

## Checkpoint 1: scope and exact encoding

This round follows NB13 (round 4 `A-global` C4).  A word is generated as
nondecreasing `b_1,...,b_{L-1}`, and it is retained exactly when the
distinguished formulas give integral `t,q` and
`b_{L-1} <= t < q`.  I use `a_min=m_0(den rho)` to form the unique
minimal integral radicand proxy `k=a_min^2 rho=j^2 u`; every retained
record has `a_min>b_1`, so it satisfies all word equations except (ii).
Thus “except (ii)” is interpreted exactly as in NB6/C3, not as an
assertion that the proxy is a genuine orbit with initial digit `b_1`.

`scan.py` records every retained record.  The script uses integer
factorisation, `Fraction`, and exact Pell multiplications only.  The
initial intended boxes are recorded in its `BOXES` constant; these may
be revised if a run exceeds the required time bound.

## Checkpoint 2: completed exact enumeration

Commands (each completed in less than 20 minutes):

```text
py -X utf8 -B scan.py 4
...
py -X utf8 -B scan.py 12
py -X utf8 -B aggregate.py
```

The output files `data-L.json` contain all 1,305,585 records in compact
form: `digits,q,u,Pell index,b1,a_min,a_min-b1,j,H,z,f,B_u(H)`, and the
number of distinct digits.  `summary.json` is the exact aggregation;
`odd-pell-pairs-L{5,7,9,11}.csv` list every occurring `(u,Pell index)`
pair with its multiplicity.  The Pell index is the positive power of
the exact fundamental norm-one unit of the order containing
`(q+2+c*sqrt(u))/2` which equals that element.

All retained rows have `a_min>b_1`, and all script assertions of
integral `t,q,z`, the squarefree split `q(q+4)=c^2u`, the Pell equation,
`k=j^2u`, positivity of `f`, and `B_u(H)|f` passed.  The records are
therefore exact arithmetic data, not floating-point or rounded data.
Here `b_1..b_{L-2}` were bounded by the first box number and
`b_{L-1}` by the second.

### C1 (COMPUTED) enumeration and empirical minimum defects

| L | box | retained words | min f | # attaining min f | min a_min-b1 |
|---:|---:|---:|---:|---:|---:|
| 4 | (100,300) | 105468 | 1 | 4 | 1 |
| 5 | (30,300) | 258463 | 3 | 872 | 7 |
| 6 | (20,200) | 313309 | 4 | 1 | 4 |
| 7 | (12,200) | 250658 | 5 | 1 | 103 |
| 8 | (9,150) | 155623 | 12 | 1 | 12 |
| 9 | (7,120) | 89486 | 30 | 14 | 636 |
| 10 | (6,100) | 68669 | 33 | 1 | 33 |
| 11 | (5,100) | 42503 | 85 | 17 | 11209 |
| 12 | (4,100) | 21406 | 88 | 1 | 88 |

Representative minimum-defect records (the full record sets are in
`data-L.json`; here digits include `t`):

* `L=4`: `(1,1,1,12)`, `q=18`, `H=2,z=1,f=1,u=11,B_u=1`.
* `L=5`: `(2,2,3,8,880)`, `q=968`,
  `a_min=9,j=5,H=5,z=2,f=3,u=6,B_u=1`, Pell index 3.
* `L=6`: `(1,1,1,1,1,80)`, `q=128`,
  `H=5,z=1,f=4,u=66`.
* `L=7`: `(2,2,3,4,5,128,553728)`, `q=557436`,
  `H=7,z=2,f=5,u=1213816890`, Pell index 1.
* `L=8`: `(1,1,1,1,1,1,1,546)`, `q=882`,
  `H=13,z=1,f=12,u=443`.
* `L=9`: `(1,1,1,1,2,2,7,9,80064)`, `q=88126`,
  `H=32,z=2,f=30,u=1941636095`, Pell index 1.
* `L=10`: nine 1's followed by 3740, `q=6050`,
  `H=34,z=1,f=33,u=3027`.
* `L=11`: `(1,1,1,1,1,1,2,2,5,8,374448)`, `q=415336`,
  `H=87,z=2,f=85,u=10781603390`, Pell index 1.
* `L=12`: eleven 1's followed by 25632, `q=41472`,
  `H=89,z=1,f=88,u=20738`.

Every record fails the NB13 upper bound appropriate to a genuine
word.  This is not a contradiction: `a_min>b_1`, so the harmonic
estimate used to prove NB13 is unavailable.  It precisely quantifies
the loss when (ii) is removed.

### C2 (COMPUTED) test of `f >= floor(L/2)-1`

This inequality held for all 1,305,585 records.  If taken as a theorem
for genuine distinguished words, it contradicts the strict NB13 upper
bound for every L=4 record.  For even `L>=6` it is too weak by itself.
For odd L, it alone contradicts the upper bound when

`(floor(L/2)-1)^2 u >= (L-2)^2`.

This occurs in 258442/258463 L=5 records, 250653/250658 L=7 records,
and in all records at L=9 and 11.  Thus 21 L=5 and 5 L=7 small-u
exceptions prevent the weak bound alone from closing the whole sampled
odd boxes.

### C3 (DEAD END) the number of distinct digits

The proposed bound `f >=` number of distinct digits among the
`L` digits `b_1,...,b_{L-1},t` is false.  It fails on 44 of 105468
L=4 records, 1322 of 258463 L=5 records, and 1 of 250658 L=7
records; it holds in the other sampled lengths.  The smallest
lexicographic/q counterexample is

`(1,1,1,12), L=4, q=18, f=1`, with two distinct digits.

The refined bound using distinct *inner* digits
`b_1,...,b_{L-1}` fails on 12 L=4 records and 589 L=5 records, with
no other sampled failures.  A least L=4 example is
`(1,2,6,90), q=100, f=1`, having four distinct inner digits.
The proved `f >= B_u(H)` (indeed `B_u(H)|f`) held for every record.

### C4 (COMPUTED) odd lengths and Pell indices

The exact pair lists are in the four CSV files.  The counts are:

| L | records | distinct u | distinct `(u,index)` pairs | index histogram (index: records) |
|---:|---:|---:|---:|---|
| 5 | 258463 | 191032 | 191105 | 1:257844, 2:350, 3:227, 4:17, 6:12, 8:2, 9:5, 12:4, 15:2 |
| 7 | 250658 | 226855 | 226860 | 1:250391, 2:188, 3:63, 4:7, 6:5, 9:2, 12:1, 15:1 |
| 9 | 89486 | 87997 | 87997 | 1:89420, 2:50, 3:13, 4:1, 5:1, 6:1 |
| 11 | 42503 | 42408 | 42408 | 1:42490, 2:11, 3:2 |

No odd record comes close to radicand integrality after ordering is
imposed: the minimum gaps `a_min-b_1` are respectively 7, 103, 636,
and 11209.  The closest L=5 case is

`(2,2,3,8,880)`, q=968, `a_min=9>b_1=2`, `u=6`,
Pell index 3, and `j=5`.

The smallest-gap witnesses at the remaining odd lengths are:

* L=7: `(1,1,1,3,5,18,16128)`, q=16896, gap 103, u=66, index 2.
* L=9: `(1,1,1,1,1,1,2,66,123420)`, q=124848, gap 636, u=39, index 3.
* L=11: `(1,1,1,1,1,1,1,2,2,3,56088)`, q=69616, gap 11209,
  u=21755, index 1.

### C5 (CONJECTURED) a weak uniform defect lower bound

For every distinguished word (including integral-radicand proxies
formed with the least `a`) and every length `L>=4`,

`f >= floor(L/2)-1`.

The conjecture passed 1,305,585 exact records and all sampled
lengths.  A proof is not supplied.  The empirical data do not justify a
sharper universal bound in terms of `L` alone, since the large
length-5 class with `f=3` remains below the length-7 and later minima
in the sampled boxes.

### C6 (COMPUTED) persisted-data verification

The independent script

```text
py -X utf8 -B verify_data.py
```

reloaded every compact record and rechecked its length, positive
integrality gap, `f=H-z`, `B_u(H)|f`, the conjectured weak lower bound,
the squarefree `c` from `q(q+4)/u`, the Pell equation
`(q+2)^2-u c^2=4`, distinct-digit count, and `H=a_min` versus `H=j` by
parity.  It passed all 1,305,585 records.

