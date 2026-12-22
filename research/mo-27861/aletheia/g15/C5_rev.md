# C5 (revised) — the next metabelian split \(C_2\)-extension screen

Revision notes (responding to `C5_ver1.md`, verdict *fixable*):

* The conclusion is now stated only for **split** extensions
  \(A_{a,b}\rtimes C_2\).  The unsupported closing sentence ("must use a
  different normal abelian subgroup or a quotient having at least rank
  three") is removed and replaced by "any other equal-order example at these
  orders lies outside the specified split family".  The nonsplit modular
  groups are recorded as an explicit boundary example and are checked by the
  screen.
* The orbit wording is corrected: the enumeration takes *one representative
  of every action orbit*, which suffices to cover every split product up to
  isomorphism; no converse ("isomorphic products have conjugate actions") is
  claimed or used.
* The screen now additionally (i) checks completeness of the class list by
  orbit–stabilizer (class sizes sum to the number of \(g\) with \(g^2=1\)),
  (ii) exhibits for each hit an explicit internal decomposition
  \(\operatorname{Aut}P_a=D\times K\), \(D\cong D_8\), \(K\) central of type
  \([2,q]\), and (iii) verifies the nonsplit modular controls.

## Claim

Let
\[
 A_{a,b}=C_{2^a}\times C_{2^b},\qquad
 \mathcal S=\{(a,1):7\le a\le10\}\cup
 \{(a,2):6\le a\le9\}\cup
 \{(a,3):5\le a\le8\}.
\]
For \(\theta\in\operatorname{Aut}(A_{a,b})\) with \(\theta^2=1\), put
\(P(a,b,\theta)=A_{a,b}\rtimes_\theta C_2\) (a **split** extension).  For
\((a,b)\in\mathcal S\) these have orders \(2^9,2^{10},2^{11},2^{12}\), and
one representative \(\theta\) of every \(\operatorname{Aut}(A_{a,b})\)-conjugacy
class of elements of order \(\le2\) suffices to cover all of them up to
isomorphism.

Among all split products \(P(a,b,\theta)\) with \((a,b)\in\mathcal S\),
\(|\operatorname{Aut}P|=|P|\) occurs only when \(b=1\), and then for exactly
one isomorphism class for each \(a=7,8,9,10\), namely the C4 group
\[
 P_a=\langle x,y,t\mid x^{2^a}=y^2=t^2=[x,y]=1,\ 
 t^{-1}xt=x^{2^{a-2}+1}y,\ t^{-1}yt=x^{2^{a-1}}y\rangle.
\]
If \(q=2^{a-2}\), then
\[
 \operatorname{Aut}P_a\cong D_8\times C_q\times C_2\not\cong P_a,\qquad
 |\operatorname{Aut}^2P_a|=1024q=64|P_a|.
\]
Thus no split \(C_{2^a}\times C_4\)- or \(C_{2^a}\times C_8\)-by-\(C_2\)
product in \(\mathcal S\), and no split \(C_{2^a}\times C_2\)-by-\(C_2\)
product other than the already-known C4 group, is a \(2\)-group \(P\) with
\(\operatorname{Aut}P\) a \(2\)-group of the same order.  Any other
equal-order example at these orders lies outside the specified split
family.

Scope: "only" is an exact statement about split products indexed by the
explicitly bounded set \(\mathcal S\).  Nonsplit extensions of
\(A_{a,b}\) by \(C_2\) are **not** covered; indeed the modular group
\(M_{2^{a+2}}=\langle t,y\mid t^{2^{a+1}}=y^2=1,\ t^y=t^{1+2^a}\rangle\) has
an abelian maximal subgroup \(\cong C_{2^a}\times C_2\), is nonsplit over it,
and satisfies \(|\operatorname{Aut}M|=|M|\) (a known class-two example from
O2, not a new tower candidate).

## Proof

**Covering by orbit representatives.**  Write \(A=A_{a,b}\) and let
\(\theta,\theta'\) be automorphisms of \(A\) of order at most two.  If
\(\theta'=\delta\theta\delta^{-1}\) with \(\delta\in\operatorname{Aut}A\),
the assignments
\[
 (a,1)\longmapsto(\delta(a),1),\qquad(1,t)\longmapsto(1,t)
\]
give an isomorphism \(A\rtimes_\theta C_2\to A\rtimes_{\theta'}C_2\).  Hence
every split product is isomorphic to one built from a representative of the
conjugacy class of its action.  The set \(\{g\in\operatorname{Aut}A:
g^2=1\}\) is a union of conjugacy classes, GAP computes the complete list
`ConjugacyClasses(AutomorphismGroup(A))`, and filtering it by
`Order(g) <= 2` yields one representative of each such class (the identity
included).  Completeness is double-checked by orbit–stabilizer: the class
sizes \(|\operatorname{Aut}A|/|C(g)|\) of the representatives sum to the
number of all \(g\) with \(g^2=1\), namely \(16,80,288,352\) for
\(b=1\), \(b=2\), \((a,b)=(5,3)\), and the other \(b=3\) rows respectively;
these totals were independently obtained by enumerating explicit matrices
in `C5_ver1.py` (1,728 actions, 230 orbits).  We do not need, and do not
claim, that non-conjugate actions give non-isomorphic products: a
representative set covering all isomorphism classes, with a single hitting
representative per \((a,b)\) shown isomorphic to \(P_a\), already proves
that the hitting isomorphism class is unique.

**Order test.**  For a finite \(2\)-group \(P\), \(|\operatorname{Aut}P|=|P|\)
forces \(\operatorname{Aut}P\) to be a \(2\)-group, and the equal-order
\(2\)-group screen is decided by the exact order of the full automorphism
group.  AUTPGRP's `AutomorphismGroupPGroup(P).size` is that order (AUTPGRP
manual §3.1-1; the `.group` component, which is the input group, is not
used).  An AUTPGRP-free cross-check exists: by `C5_ver1.py`, the subgroup of
\(\operatorname{Aut}P\) stabilizing \(A\) has order
\(|C_{\operatorname{Aut}A}(\theta)|\cdot|\ker(1+\theta)|\); this already
exceeds \(|P|\) for 218 of the 230 orbits, and of the three \(b=1\)
survivors per row two admit an extra automorphism moving \(A\)
(\(x\mapsto xt\), resp. exchanging \(t,y\)), leaving exactly C4.

**Enumeration result** (`C5_check1.g`, repeated by `C5_screen.g`):

| \(b\) | \(a\) | \(|P(a,b,\theta)|\) | action classes | hits with \(|\operatorname{Aut}P|=|P|\) |
|---:|---:|---:|---:|---:|
| 1 | 7,8,9,10 | 512,1024,2048,4096 | 10 each | 1 each |
| 2 | 6,7,8,9 | 512,1024,2048,4096 | 20 each | 0 each |
| 3 | 5 | 512 | 26 | 0 |
| 3 | 6,7,8 | 1024,2048,4096 | 28 each | 0 |

For each of the four hits, `IsomorphismGroups` returns an isomorphism to
\(P_a\).

**Tower for the hits.**  The C4 argument (`aletheia/g14/C4_rev.md`,
rechecked in `C5_ver1.md` §5) is algebraic: with \(q=2^{a-2}\) it produces
generators \(\lambda,s,u,v\) of \(\operatorname{Aut}P_a\) of orders
\(4,2,q,2\) with
\[
 s\lambda s=\lambda^{-1},\qquad [u,\lambda]=[u,s]=[v,\lambda]=[v,s]=[u,v]=1,
\]
so \(\operatorname{Aut}P_a\cong D_8\times C_q\times C_2\).  \(P_a\) has class
three and this group has class two, so they are non-isomorphic.  The
screen confirms the decomposition computationally on the genuine pc image
\(H=\operatorname{Image}(\operatorname{IsomorphismPcGroup}(\operatorname{AutomorphismGroup}(P)))\):
it finds involutions \(r\notin Z(H)\), \(s\) with \([r,s]\ne1\) generating
\(D\cong D_8\) (IdGroup \([8,3]\)), a complement \(K\) of \(D\cap Z(H)\) in
\(Z(H)\) of type \([2,q]\), and checks \(D\cap K=1\), \(|D||K|=|H|\); as
\(K\) is central, \(H=D\times K\).  By Bidwell–Curran–McCaughan
(Arch. Math. 86 (2006) 481–489), since \(D_8\) is indecomposable
nonabelian and shares no direct factor with \(C_q\times C_2\),
\[
 |\operatorname{Aut}(D_8\times C_q\times C_2)|
 =|\operatorname{Aut}D_8|\,|\operatorname{Aut}(C_q\times C_2)|\,
 |\operatorname{Hom}(D_8,C_q\times C_2)|\,|\operatorname{Hom}(C_q\times C_2,C_2)|
 =8\cdot2q\cdot16\cdot4=1024q,
\]
which is \(64|P_a|\) since \(|P_a|=16q\).  The screen recomputes
\(|\operatorname{Aut}H|\) directly.  So the four hits are not fixed points
and grow strictly at step two (this alone does not exclude longer periods
for these groups).

**Nonsplit boundary example.**  In \(M=M_{4n}\), \(n=2^a\), every
\(t^iy^e\) with \(i\) odd has order \(2n\), so no involution lies outside
\(A=\langle t^2,y\rangle\cong C_n\times C_2\): \(M\) is nonsplit over \(A\).
Images of \(t\) may be any of the \(2n\) elements of order \(2n\) outside
\(A\) and \(y\) may go to \(y\) or \(t^ny\), giving \(|\operatorname{Aut}M|
=4n=|M|\).  This shows the split qualification is essential and is not a
counterexample to the split statement. \(\square\)

## Computational checks

All scripts use GAP 4.16.1 with `-q -b -o 8g` under `timeout`, read no
research file, and use only GAP and AUTPGRP.

* `C5_check1.g`/`C5_check1.out`: exhaustive enumeration; hits and tower
  orders \(|H_2|=32768,65536,131072,262144\); controls D8 (id \([8,3]\)) and
  \(P_4\) (first image id \([64,196]\), \(|H_2|=4096\)).
* `C5_check2.g`, re-run in this revision (`C5_rev_check2.out`): first images
  have class 2, rank 4, derived order 2, centres \([2,2,32]\), \([2,2,64]\),
  \([2,2,128]\), \([2,2,256]\), and second-step ratio 64.
* `C5_ver1.py` (no GAP), re-run: per-row actions/orbits
  \(16/10,\ 80/20,\ 288/26,\ 352/28\); no \(b=2,3\) survivor.
* `C5_ver1.g` (verifier): split survivors, C4 decomposition data and
  modular nonsplit control for \(a=4,7,8,9,10\): `VERIFIER PASS`.
* `C5_screen.g` (rewritten): checks class counts and the orbit–stabilizer
  involution totals; that every product has order \(2^{a+b+1}\); every
  hit/non-hit via `.size`; hits only for \(b=1\), exactly one per row, each
  isomorphic to \(P_a\); \(H_1\) a \(2\)-group of order \(|P|\), class 2
  versus class 3 for \(P\); the explicit \(D_8\times[2,q]\) decomposition of
  \(H_1\); \(|H_2|=1024q=64|P|\); the D8 and \(P_4\) known-answer controls
  (including \(H_1(P_4)\cong D_8\times C_4\times C_2\) by
  `IsomorphismGroups`); and the modular controls \(a=7..10\)
  (\(|\operatorname{Aut}M|=|M|\), no involution outside any abelian
  maximal subgroup of type \([2,n]\)).  It ran in about 240 s to the single
  line

```text
SCREEN PASS
```

## Relevance

This closes a natural constructive extension of C4 at orders
\(2^9\)–\(2^{12}\): replacing the \(C_2\) bottom factor by \(C_4\) or \(C_8\)
in a split \(A\rtimes C_2\) gives no equal-order \(2\)-automorphism
candidate, and the only \(b=1\) split candidate at each order is the
already-known C4 group, which grows by \(64\) at step two.  Future
construction need not spend search budget on these split metabelian
\(C_{2^a}\times C_{2^b}\)-by-\(C_2\) slices; any other equal-order example at
these orders lies outside the specified split family (e.g. nonsplit
extensions, which the modular groups show do contain equal-order
examples, or other normal-subgroup/quotient shapes).
