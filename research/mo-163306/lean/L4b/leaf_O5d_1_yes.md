# YES attack on `leaf_O5d_1`

No witness was found in 12 evaluations. The best score is **91.42857142857143**
(`yes_leaf_O5d_1/cand_12.g`; candidates 1, 6 and 7 tie).

## Shape forced by the branch

1. $MN=P$, $P/D\cong C_4\times C_2^2$, $M/D\cong C_2^2$ and
   $N/D\cong C_4$; write the quotients as the plane $\langle b,c\rangle$
   and the cycle $\langle t\rangle$ respectively.
2. The $r=d=1$, $b=1$ data give
   $H_G\le H_N$ for every $N<G<P$, while `plane` gives $H_MN=P$ and
   $H_M/A\cong C_2^2$ for $A=H_D$.
3. `middle` gives $(H_ND)/D\cong C_2$, and $s\ge2$ gives
   $[S:U]\ge4$, with $K_N=IS$, $K_M= C_M(H_M)$ and
   $[\Omega_1Z(M):\Omega_1Z(P)]=2$.
4. O5d-1 has incomparable equal-order
   $\Lambda_i(D)$ and $\Lambda_i(N)$ below the first vanishing level; the
   terminal terms are distinct equal-order subgroups of $U$ and $R$.
5. A witness must additionally have faithful $P/N$-action on $N^{ab}$,
   $|M'|=|N'|\ge16$, $M'\ne N'$, $d(P)\ge3$ and $|P|\ge8192$.

## Candidate log

| candidate | score | result and diagnosis |
|---|---:|---|
| `cand_1.g` | 91.428571 | Order 8192, \(d(P)=5\), MNmatch \(13/14\), Gmatch \(37/42\). The only kernel-invariant failure is the conjugacy-class order/size distribution. The overgroup failures are \(\Omega(P,2,1)\) orders \(256,1024,256\) on the three lines and the same class-distribution invariant. This is the O6-shaped base, with \(b=2\): the CD tops of all three overgroups escape \(H_N\). |
| `cand_2.g` | 10 | Extra pc generator makes \(d(P)>5\); the evaluator refuses the excessive number of \(C_2^2\)-kernels. |
| `cand_3.g` | 0 | Invalid/non-confluent pc presentation; GAP reaches `EvMain` without producing an evaluation. |
| `cand_4.g` | 0 | Invalid/non-confluent pc presentation. |
| `cand_5.g` | 0 | Invalid/non-confluent pc presentation. |
| `cand_6.g` | 91.428571 | Changing \(g_3^2\) does not move either of the failed invariant bundles. |
| `cand_7.g` | 91.428571 | Changing \(g_1^2\) by a central involution leaves the same 13/14 and 37/42 matches. |
| `cand_8.g` | 10 | Independent \(g_{14}\) direction gives \(d(P)>5\). |
| `cand_9.g` | 0 | The attempted independent actions give an invalid pc system. |
| `cand_10.g` | 10 | Added exterior direction gives \(d(P)>5\). |
| `cand_11.g` | 0 | The \(g_{14}\) action is not collector-compatible. |
| `cand_12.g` | 91.428571 | The \(g_6\)-cost is transported from \(g_5\) to \(g_2\), so it cancels on \(g_2g_5\). Computed CD weights confirm \(H_MN=P\), but the optimal overgroup pairs still contain \(g_1g_4\) and \(g_3\) outside \(H_N\); hence \(b=2\), not \(b=1\), and the score remains unchanged. |

The 13/14 kernel split is displayed in the candidate-1 diagnostic as:
four conjugacy classes of involutions, each of size eight, on the
\(N\)-side disappear, while several order-2 and order-4 class partitions
are redistributed; all 13 coarse isomorphism
invariants agree. Thus isomorphism does not fail because of order, abelian
invariants, centre, derived/lower/upper series, exponent, Frattini,
\(\Omega\), \(\Agemo\), rank, or centralizer of the derived subgroup.

## Structural lessons

* A high evaluator score does not by itself put the marking in O5: the
  inherited 91.43 base is in the \(b=2\) line-transversal shape.
* In this pc model, symmetrising the \(g_2/g_5\) action does produce the
  required plane \(H_MN=P\); it changes one exterior cost without
  changing any scored invariant bundle.
* The remaining obstruction is simultaneous deletion of the exterior
  overgroup tops. Altering the already-cancelling \(g_{11}\) relations on
  \(g_1,g_4\) makes the collector inconsistent, and exterior shears on
  \(g_3/g_4\) do not lower the CD weight.
* The branch's level-tower requirements are stronger than the evaluator's
  coarse score, and none of candidates 1--12 was established to satisfy
  `O5.apart`.
* No construction supplies a counterexample to the uniform NO lemma in
  `leaf_O5d_1_draft.md`; failures occur outside its \(b=1\) hypothesis or
  still fail the witness isomorphisms.

## NO-side lemmas suggested by the failures

1. **Branch-membership obstruction (candidate-local, proved by CD weights).**
   If an otherwise Case-2 marking has an intermediate \(G\) with an
   optimal first coordinate \(A\langle x\rangle\), \(x\notin H_N\), then
   \(H_G\nleq H_N\), so \(b\ne1\). Such a marking cannot refute `leaf_O5d_1`.
2. **Plane/line separation in the base collector.** Adding
   \([g_6,g_2]=g_{12}\) raises the \(g_2g_5\)-line to the CD maximum and
   makes the two \(M\)-directions span the plane. Since the \(g_1g_4\) and
   \(g_3\) line weights stay maximal in their overgroups, this change
   creates the plane condition but not the \(b=1\) condition. This was
   checked by explicit subgroup/centralizer products, not inferred from
   the score.
