# L7b review — `leaf_O4_strictEven_partialLarge`

**Verdict: minor.** Do not accept the claimed all-rank closure. The
exponent-eight, class-at-most-three, \(E\not\le T\) argument is the
right comparison, and every local identity I tested holds, but three
sentences on its critical path are not proved in the text. Residuals
A–C stay open. The leaf is not closed.

## 1. Mechanical screen

GAP 4.16.1, `leaf_O4_strictEven_partialLarge_b_check.g`, no assertion
failures. Every printed vector matches §7:

| block | output |
|---|---|
| quartic small | [6508, 526, 2628, 0, 0, 0, 101552, 6164] |
| quartic controls 4096 | [2, 2, 1, 1, 1, 1, 0, 0] |
| length | [4978, 4225, 12, 0, 25342, 6960, 12, 12] |
| double/action | [256, 64] |
| triple | [9498, 4485056, 64, 480674, 2] |
| graph | [64, 384, 96, 288] |
| extra | [13732, 64, 84, 72, 400, 88, 8064] |
| radical | [99, 42, 32, 276, 0, 389744, 32] |
| finish | [0, 214] |
| radical equality | [2048, 1024, 256] |
| strict-derived | [1024, 256, 4, 2, 2] |

The \(J_2\not\le K\) slot is 0, as the draft says. These are local
implications, not witnesses.

Separate probes, class at most 3 and elementary centre, orders at most
64:

* quartic identity (6): 93 groups, 0 failures.
* \(H'\le\langle\text{squares of }H\rangle\): 116 groups and 2753
  subgroups, 0 failures.
* involution expansion: 1030 hits, 0 failures.
* an \(E\)-lift centralizes the square subgroup: 3094 trials, 0
  failures.

## 2. Citations

The route uses F2–4 and F13–16 (CLOSED-VERIFIED), L3 §§1–3 and §8
(not §9), and the minimum-witness form of F4. It does not cite L6 §5a
as previously proved; it repairs that gap. It does not use the
conditional class-3 power descent, r12 Lemmas 6/18/27, r13 O4
exclusion, H8.4, lift-independence of raw squares \(b_v\), or
complementary planes. §§2–3 and the plane calculations after the
finish are not inputs to the claimed closure. I did not certify them.

## 3. What checks

Under \(\mathrm{cl}(P)\le3\) and \(Z(P)\) elementary, (6) is the
class-3 collection: \(\Phi(P)\) is abelian, \(x^4\in R\), \(x^8=1\),
and \((xg)^4=x^4 g^4 q(x,g)\). From (6), each \(q\)-value on \(Y\) is a
product of fourth powers, so \(\Phi(Y')\le K(Y)\).

The L6 fibre gap is repaired for \(b_0\in E-T\). Then \(q(b_0,D)=1\)
and \(b_0^4=1\), so \((b_0 d)^4=d^4\). Also \(q(t^2,d)=1\) and
\(t^4\in R\), so \((t^2 d)^4=d^4\). Thus the fourth-power count on
\(V\) is exactly twice the count on \(D\).

F4 plus the cyclic quotient does give the even form. For a line,
\(G_v/(D\langle b\rangle)\cong N/D\cong C_4\), so an involution outside
\(N\) lies in \(bD\cup bt^2 D\). (6) then forces \((bd)^4=1\). That
element lies in \(M\) outside \(D\langle b_0\rangle\), so the count on
\(M\) is strictly larger. An isomorphism forces an odd element of
order 4. Using it as \(t\) kills the \(\langle t^4\rangle\) factor and
gives (7). This is the repair of L6 §5a, and it is complete for
\(b_0\in E\). The parenthetical claim without \(E\) is not needed and
is not proved (\(q(b_0,d)\) need not vanish).

(8) by the intrinsic set \(\mathcal E\) checks, once \(B\) is used:
\([b_0,t]\in B\), so \(r_{b_0}=[b_0^2,t]\in\langle z\rangle\), and the
unequal case is the one in which this value is \(z\notin K_1\).
(9a) checks: an odd radical element would force \(Y_2\le K\), against
(8); equality of radicals on the weak line spreads by isomorphism.
The concrete equality \(\mathcal R(M)\cap D=\mathcal R(N)\cap D\)
supplies the involution \(b_0 d\), without asking a kernel isomorphism
to preserve \(D\).

Line 231 correctly gives \([b_0,A]=1\). The projected-dimension
sentence in (11a) is fair: \(N\) lies in every line, so
\(\Phi(N)R\le\Phi(G_v)R\) and equal \(|\Phi(G_v)R|\) is the projected
order. The ratio \(|\Phi(M)R|/|\Phi(N)R|=2^{1-b_1}\) is correct,
because \(R\le U\) and \(R\le W\) and the centres are intrinsic.

## 4. Why the closure is not accepted

Three unproved sentences sit on the path that the finish cites.

1. **Alignment.** “Thus \(Q_b\not\le K Y_2\)” has no reason in the
   text. It is one sentence from (8): \(X_2=\Phi(D')Q_b\), and
   \(\Phi(D')\le K\), so \(Q_b\le K Y_2\) forces \(K(M)=K(N)\).
   (9), and therefore \(z\notin K(N)\), depends on it. The finish
   cites (8)–(9) for that exclusion.

2. **\(b_0\) centralizes \(\Phi(M)\), not only \(A\).** (11a) uses
   this to keep a member of \(W-R\) out of \(\Phi(M)R\) when
   \(b_1=1\). The finish uses it to drop \(\langle b_0\rangle\) from
   \(\mathcal H(M)\). Line 231 gives only \([b_0,A]=1\). The missing
   step is the class-3 three-subgroup lemma on \([b_0,[D,B]]\):
   \([b_0,D]\le U=Z(M)\) and \(B\) is abelian, so both other triple
   commutators vanish. The local probe found no counterexample, but
   the text does not contain the lemma. Without it the lower bound
   in (11a) fails to cover \(b_1=1\), and \(A\cap U\le R\) is not
   secured.

3. **\(D_q'\le A\).** \(A=\Phi(D)\) is the square subgroup, not the
   Frattini subgroup. The punchline needs the commutator
   \([b_0,d]\in U-R\) to lie outside \(D_q'\). (6) puts squares of
   commutators in \(K(D)\); it does not put the commutators
   themselves in \(A\). The required identity, for class at most 3,
   is \((yc)^2=y^2 c^2[c,y]\) with \([c,y]\) central, so every triple
   commutator is a product of squares, and then every commutator is.
   Subgroups inherit it. The later plane text sometimes redefines
   \(\Phi\) as “squares and commutators”; that reading is not
   available in §4–§5, and it is not how \(\Phi\) was defined.

Insert those three sentences and the exponent-eight cell closes.
As written it does not.

## 5. Residuals

Unchanged from §6, plus the cell the draft claimed to close:

* **A:** \(E\le T\).
* **B:** \(E\not\le T\), \(\mathrm{cl}(P)\ge4\).
* **C:** \(E\not\le T\), \(\mathrm{cl}(P)\le3\), exponent dividing 4.
* **exp8:** \(E\not\le T\), \(\mathrm{cl}(P)\le3\), exponent 8.
  Not closed. The only missing pieces are the three sentences in §4.
