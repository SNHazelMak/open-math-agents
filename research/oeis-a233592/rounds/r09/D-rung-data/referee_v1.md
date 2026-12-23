# Referee v1 — D-rung-data

**Overall verdict: accept** for the new finite computations, especially C3 and C4. These are rational Mapika nodes, not instances of the integer-radicand hypotheses. There is no proof or disproof of the proposed longer-rung implication here.

## C1 — PROVED, trivial_or_known

The identity is a rescaling of `submit/oeis-a233592.R1.H1.R1.lean:38–62` (`common`, `odd_norm`, `even_norm`), not the H2 file named for indexing. Those lemmas are stated over the integers, so one should transfer the algebra, **not** invoke them literally with rational $k$. Here is the transfer. Positive digits and length at least two ensure positive entries and determinant magnitude $\delta=\prod_i w_i$. Substitute $\delta t=2BD$ into the radicand equation multiplied by $\delta$, then divide by 2:

$$kCD(BC+\delta)=AB(AD+\delta).$$

For odd length $AD+\delta=BC$, so cancellation of $C$ gives $kD(BC+\delta)=AB^2$. Multiply by $A$ and use $AD=BC-\delta$ to get $B^2(kC^2-A^2)=k\delta^2$. For even length $BC+\delta=AD$, so cancellation of $A$ gives $kCD^2=B(AD+\delta)$. Multiply by $C$ and use $BC=AD-\delta$ to get $D^2(A^2-kC^2)=\delta^2$. The last digit $s>0$ divides $B,D$ by matrix multiplication; division by $s^2$ gives C1, including positivity since $k>0$. This is not a new norm theorem.

## Reproducibility and completeness

I checked `notes/math.md`, `notes/notebook.md` (NB1–NB27), `notes/mapika_terminal_words.md`, the R1 hypotheses (`upstream/oeis-a233592.R1.lean:1086–1117`) and both cited submission files. Earlier integer-case exclusions and related scans (notably NB10, NB16, NB19, NB22) do not supply the reported complete rational-node classifications.

`probe.py` uses the correct positive divisor list for $HG^2=8ACB^2D^2$ and exact filters. The radicand equation is satisfied **by construction**, not separately asserted as the prose says. `probe.py`'s size-band count is restricted to integer $Z$; `dist_extra.py` correctly checks the rational band and both norm identities. The JSON field `d` in `probe.py` denotes $k-m^2$, not `middle_d`. No floating point or probabilistic screening was needed.

**Reruns:** I copied the submitted scripts unchanged into `referee_v1` and ran `py -B -X utf8 probe.py 12 4 4`, `py -B -X utf8 probe.py 1 12 10` and `py -B -X utf8 dist_extra.py` there. The outputs `results_12_4_4.json`, `results_1_12_10.json`, `dist_extra.json` all matched the originals byte-for-byte. The duplicate files were then removed.

**Independent check:** from the repository root run `py -B -X utf8 research\oeis-a233592\rounds\r09\D-rung-data\referee_v1\independent.py`. It imports neither submitted script. It builds matrices by left multiplication in reverse, checks the determinant against the signed digit product, calculates

$$k=\frac{A^2t^2+qB^2}{C^2t^2+qD^2}$$

from the constant terms modulo $y^2=ty+t^2/q$, and separately verifies the linear-term identity and all digit and divisor restrictions.

For length five, divide $E,G,H$ by their positive gcd to get $e,g,h$. Write $r=\gcd(t,g),\,t=ru,\,v_0=g/r$. Then $q(eu+v_0)=hru^2$ and $\gcd(eu+v_0,u)=1$, so $j=hr/(eu+v_0)$ is a positive integer and $q=ju^2$. Conversely, for each $r\mid g$ and $j\mid hr$, recover $u=(hr/j-v_0)/e$, enforcing integrality, coprimality and the digit bounds. All $j$ occur uniquely as $i\ell$ with $i=\gcd(h,j)\mid h$, $\ell\mid r$ and $\gcd(h/i,\ell)=1$. The upper cutoff on $j$ uses only $u\ge\lceil w_4/r\rceil$. Trial division is exact. This independently exhausts unbounded $t,q$ without generating the submitted $W$ list. For the distinguished searches, $t=2BD/\delta$ and $q=2AD/\delta$ (odd) or $2BC/\delta$ (even), by substituting the determinant sign into $Ht/(E+\delta)$. Both quotients were tested for exact integrality.

## C2 — COMPUTED, minor

All 4,368 words yielded 2,377 nodes (2,364 distinguished, 13 others). The independent script asserts **set equality** with the five reported rows, including every $t,q,k$. The non-distinguished intervals, lack of integral $k$, denominator multiset, gap counts, negative sign and eight non-squarefree reduced values are correct. In row order the reduced terminal values are $9,17,13,89,147$; only the first and last are non-squarefree. No non-distinguished node meets the full H2 conjunction.

Two local corrections:

* Line 74: $d=w_2$, **not** $w_3$, by the stated zero-based indexing. The listed pairs and gcd equality are correct for $w_2$. For $(1,1,2,6,9)$ the displayed pair starts with 2, not $w_3=6$. Taking $d=w_3=e$ would make $d\mid ce$ tautological.
* Lines 69–70: the $q=85$ denominators are **720 and 180**, not the last two displayed classes (180 and 11). The 11 comes from $q=143,m=5$. The common sign and gcd equality alone do not distinguish the five rows; the actual digit pairs do.

## C3 — COMPUTED, accept

31,824 words, 13,376 distinguished nodes; $k$ and $Z$ always fractional, $0<Z<w_4^2$ always, 10,099 middle-square numerator hits. The minimum $879/1477681$ and the entire reported witness $(w,t,q,k,Z)$ reproduce exactly.

## C4 — COMPUTED, accept

24,310 words, 11,205 distinguished nodes; $k$ always fractional, $0<Z<w_5^2$ always. The minimum $1/3364$ and witness reproduce. The 28 integral-$Z$ nodes are precisely:

| Word | Ranges | $Z$ | Count |
|---|---|---:|---:|
| $(2,x,3,6,8,9,10,10)$ | $2\le x\le3$ | 1 | 2 |
| $(2,x,5,5,6,7,8,s)$ | $2\le x\le5,\ 8\le s\le10$ | 1 | 12 |
| $(4,x,5,5,6,7,8,s)$ | $4\le x\le5,\ 8\le s\le10$ | 4 | 6 |
| $(5,x,8,8,9,9,9,s)$ | $5\le x\le8,\ 9\le s\le10$ | 9 | 8 |

None passes $d^2\mid Z$. The stated minimal values 1 and 7 are correct, not unique. The third example is lexicographically first with $Z=4$; the first with $Z=9$ is $(5,5,8,8,9,9,9,9)$. The three displayed examples are not a complete list of minimizers.

## C5 — DEAD END, minor as a computational observation only

The numerator hit vectors in order $(c,d,e,s)$ are $(10618,10099,10293,6186)$ and $(8594,9094,9169,6102)$. The reported finite diagnostics are true. However, **the Lean problem does not lose integrality of $Z$ at longer lengths**: its premise $k=m^2+\text{integer}$ already implies it. Every tested longer node violates that premise. Even at lengths 5 and 6 the all-ones distinguished words have respectively $(t,q,k,Z)=(30,48,100/39,4/39)$ and $(80,128,66/25,1/25)$, as verified by `controls()`. The comparison cannot establish failure of an integer-$k$ proof.

**PROVED clarification.** Write $(r,v)$ for the top prefix row in odd parity and bottom prefix row in even parity, before the four suffix digits. Direct multiplication gives

$$X=rce+d(rc+v)(e+1).$$

Thus $X>(d+1)rce$. For a nonempty prefix $r\ge P$ in odd parity or $r\ge P/m$ in even parity, by the first matrix and the recurrence multiplying by each next digit and adding a nonnegative entry. For positive ordered nodes with $k<(m+1)^2$ this proves the size band in general by C1: $Z/d^2<k/(d+1)^2$ or $Z/d^2<m^2/(d+1)^2$, respectively, and $m\le d$. The radicand bound here holds by the Mapika inverse branches (ordered digits, $t\ge s,\ q>t$, both equations) or by the explicit checks in the finite boxes.

The actual issue is cancellation. Under integral $k$, `row_dvd` still supplies $g^2\mid Z$ for $g=\gcd(d,ce)$, since $g$ divides both final first-column entries. But $X/g\equiv r(ce/g)\pmod{d/g}$, so the old coprimality step requires control of $r$ after cancellation. For $(2,2,5,5,6,7,8,8)$, $r=70,v=60,P=100,d=7,g=1,X=33600,Z=1$. The norm identity, row content and band alone therefore do not force $d^2\mid Z$; this is **not** a counterexample with integer $k$. C5 should be confined to that weaker statement and the finite numerator statistics.
