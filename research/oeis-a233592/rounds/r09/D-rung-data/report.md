# D-rung-data exact computational report

All arithmetic in the scripts is exact integer/Fraction arithmetic; sympy is used only for exact factorization/divisor generation.

## Scope

C1-Cn below distinguish the full Mapika divisor enumeration from the distinguished branch. Word indices follow `submit/oeis-a233592.R1.H2.R1.lean`: the matrix word is `w[0]..w[n-1]`, followed by terminal digit `t` and fixed tail `q`.

## Executable corpus

- `probe.py` is the exhaustive Mapika divisor enumerator. It generated `results_12_4_4.json` for the final length-5 run and `results_1_12_10.json` for the final distinguished length-7/8 run.
  - Length-5 command: `py -X utf8 research\oeis-a233592\rounds\r09\D-rung-data\probe.py 12 4 4`.
  - Distinguished command: `py -X utf8 research\oeis-a233592\rounds\r09\D-rung-data\probe.py 1 12 10`.
- `dist_extra.py` adds rational-denominator and size diagnostics; command:
  `py -X utf8 research\oeis-a233592\rounds\r09\D-rung-data\dist_extra.py`.
  Its output is `dist_extra.json`.
- A trial with full length-5 cap 14 and distinguished caps 10/8 was stopped at 12 minutes without output, before the 20-minute per-computation limit; cap 12 completed and is the reported exact box.

The enumerator constructs
\[
 (A,B;C,D)=\prod_{i<n}(w_i,w_i;1,0),\quad
 E=AD+BC,\ G=2BD,\ H=2AC,\ \delta=|AD-BC|.
\]
For completeness it enumerates every positive divisor \(W\mid HG^2\), keeps precisely those with
\(E\mid W-G\), \(W>G\), \(t=(W-G)/E\ge w_{n-1}\), \(W\mid Ht^2\), and
\(q=Ht^2/W>t\). The script asserts both exact Mapika identities in every retained node. The distinguished
divisor is characterized exactly by \(\delta t=G\).

## PROVED

**C1 (four-suffix norm identity, lengths 7 and 8).**
Let the final four matrix digits be \(c,d,e,s=w_{n-4},w_{n-3},w_{n-2},w_{n-1}\), put
\(P=\delta/(cdes)\), and define
\[
 Z=\begin{cases}kC^2-A^2&n\ \text{odd}\\A^2-kC^2&n\ \text{even},\end{cases}
 \qquad
 X=\begin{cases}B/s&n\ \text{odd}\\D/s&n\ \text{even}.\end{cases}
\]
On the distinguished branch, \(kC(Ct+2D)=A(At+2B)\) and \(\delta t=2BD\). If \(n\) is odd, the
determinant is \(-\delta\), so `odd_norm` in the cited Lean file gives
\(X^2Z=k(Pcde)^2\). If \(n\) is even, `even_norm` gives \(X^2Z=(Pcde)^2\).
These are exact integer/rational identities after cancellation of \(s^2\), so \(Z>0\) in the real distinguished
corpus. Hypotheses checked here: only the distinguished divisor is used, all quantities are nonzero, and the
word/radicand equations are asserted by the enumerator. The script checked this identity on every reported
length-7 and length-8 node.

## COMPUTED

**C2 (complete length-5 divisor box, cap 12).**
All nondecreasing \(5\)-digit words with \(1\le w_i\le12\) were enumerated by the divisor rule above.
There are 2377 terminal nodes: 2364 distinguished and 13 non-distinguished. The 13 non-distinguished
nodes are exactly
\[
\begin{array}{c|c|c}
\text{word}(m)&t&q\\\hline
(1,1,2,6,9)&30&32\\
(1,1,3,6,6)&27&30\\
(m,2,3,6,10),\ m=1,2&45&48\\
(m,2,8,8,12),\ m=1,2&80&85\\
(m,7,9,9,10),\ 1\le m\le7&132&143.
\end{array}
\]
Their radicands are respectively \(72/25,\ 85/27,\ 52m^2/27,\ 1513m^2/720,\ 351m^2/275\), so
none is integral although all lie strictly between \(m^2\) and \((m+1)^2\). Thus there are zero instances
satisfying the integer-radicand part of R1.H2 at \(n=5\), hence zero instances satisfying its full
squarefactor hypothesis.

The elementary separator seen in this complete box is the reduced denominator of \(k\): its multiset is
\(\{25^1,27^3,275^6,720^1,180^1,11^1\}\). The last two denominator classes are \(m=1,2\) in the \(q=85\)
row, and the denominator \(11\) is the \(m=5\) cancellation in the \(q=143\) row. More structural invariants:
all 13 have \(\delta t-G<0\); their terminal gaps \(q-t\) have counts
\(2:1,3:3,5:2,11:7\); and 8 have the stipulated non-squarefree reduced terminal value
(\(q=32\) once and \(q=143\) seven times), while 5 have the R2 squarefree value. In the notation of C1,
the chosen middle suffix digit \(d=w_3\) always satisfies \(d=\gcd(d,ce)\); the middle-digit/adjacent
pairs are \((2,1\cdot6)\), \((3,1\cdot6)\), \((3,2\cdot6)\), \((8,2\cdot8)\), and
\((9,7\cdot9)\). Thus gcd and sign expose the exact five structural rows, but none of these invariants
turns a fractional radicand integral: denominator cancellation remains the only separating fact in the box.

**C3 (distinguished length 7, cap 12).**
There are 13,376 distinguished terminal nodes. Every node has \(k\notin\mathbb Z\), \(Z>0\), and
\(0<Z<d^2\) as a rational inequality, where \(d=w_4\) is the penultimate digit of the three inner
suffix digits \((c,d,e)=(w_3,w_4,w_5)\). No \(Z\) is integral, so the literal test \(d^2\mid Z\) is
inapplicable on all 13,376 nodes. The smallest exact \(Z/d^2\) found is
\[
 \frac{879}{1477681}
\quad\hbox{at}\quad
(1,1,1,1,12,12,12),\ t=66912,\ q=72078,
\ k=\frac{4064496}{1477681},\ Z=\frac{126576}{1477681}.
\]
Clearing the denominator is not a surrogate for the Lean argument: \(d^2\) divides the numerator of
\(Z\) in 10,099 cases, but divides no integral \(Z\), since there is no integral \(Z\) at all.

**C4 (distinguished length 8, cap 10).**
There are 11,205 distinguished terminal nodes. Again \(k\notin\mathbb Z\), \(Z>0\), and
\(0<Z<d^2\) for all nodes, now with \(d=w_5\) and \((c,d,e)=(w_4,w_5,w_6)\). Exactly 28 values of
\(Z\) are integers:
- 18 nodes have suffix triple \((6,7,8)\), with \(Z=1\) in 12 and \(Z=4\) in 6;
- 8 nodes have \((9,9,9)\), all with \(Z=9\);
- 2 nodes have \((8,9,10)\), both with \(Z=1\).
All 28 have \(0<Z<d^2\), and none satisfies \(d^2\mid Z\). The minimal exact exceptions are
\[
\begin{array}{c|c|c}
\text{word}&Z&d\\\hline
(2,2,3,6,8,9,10,10)&1&9\\
(2,2,5,5,6,7,8,8)&1&7\\
(4,4,5,5,6,7,8,8)&4&7.
\end{array}
\]
The first two attain the minimum integer \(Z=1\); the second line is the minimum divisor digit
\(d=7\) among integer-\(Z\) nodes. For comparison, the smallest rational \(Z/d^2\) is
\(1/3364\), at \((1,1,1,1,1,10,10,10)\), \(t=107880\), \(q=117738\), with
\(Z=25/841\).

## DEAD END

**C5 (literal rung lift from lengths 5/6 fails at lengths 7/8).**
At lengths 5/6 the Lean proof can use an integral \(Z\), obtain \(d^2\mid Z\), and contradict
\(0<Z<d^2\). The computed generalization does retain positivity and the strict rational band at
lengths 7/8, but it loses the indispensable integrality hypothesis: length 7 has no integral \(Z\),
and length 8 has only 28 integral \(Z\), all satisfying the band and not the divisibility. Conversely,
testing \(d^2\) against the numerator of reduced \(Z\) is not a substitute—the expected middle digit
passes in 10,099/13,376 and 9,094/11,205 cases, while the neighboring suffix digits also pass in
comparable numbers (see `dist_extra.json`). Thus C1's exact norm identity and the size band are valid
support, but neither chooses \(d\) nor yields a contradiction without a further proof that the
relevant normalized \(Z\) is an integer and that its denominator/content cannot cancel the \(Pcd e\)
term.
