# C5 — the next metabelian \(C_2\)-extension screen

## Claim

Let
\[
 A_{a,b}=C_{2^a}\times C_{2^b},\qquad
 \mathcal S=\{(a,1):7\le a\le10\}\cup
 \{(a,2):6\le a\le9\}\cup
 \{(a,3):5\le a\le8\}.
\]
For \(\theta\in\operatorname{Aut}(A_{a,b})\) with \(\theta^2=1\), put
\(P(a,b,\theta)=A_{a,b}\rtimes_\theta C_2\).  The set of all \(P(a,b,\theta)\)
with \((a,b)\in\mathcal S\) consists of one representative of every
\(A_{a,b}\)-involutive-action orbit, up to isomorphism, and has orders
\(2^9,2^{10},2^{11},2^{12}\).

In this finite family, \(|\operatorname{Aut}P|=|P|\) occurs only when
\(b=1\), and then there is exactly one isomorphism class for each
\(a=7,8,9,10\).  It is the C4 group
\[
 P_a=\langle x,y,t\mid x^{2^a}=y^2=t^2=[x,y]=1,\ 
 t^{-1}xt=x^{2^{a-2}+1}y,\ t^{-1}yt=x^{2^{a-1}}y\rangle.
\]
If \(q=2^{a-2}\), then
\[
 \operatorname{Aut}P_a\cong D_8\times C_q\times C_2,\qquad
 |\operatorname{Aut}^2P_a|=1024q=64|P_a|.
\]
Thus none of the \(C_{2^a}\times C_4\)- and
\(C_{2^a}\times C_8\)-by-\(C_2\) extensions (with the bounds above), and
no member outside the already-known C4-type member, supplies a
\(2\)-group \(P\) with
\(\operatorname{Aut}P\) a \(2\)-group of the same order.

Here and below, the word “only” is an exact statement about the explicitly
bounded family \(\mathcal S\), not a statement about all semidirect
products of this shape.

## Proof

Write \(A=A_{a,b}\) and let \(\theta,\theta'\) be automorphisms of \(A\) of
order at most two.  If \(\theta'=\delta\theta\delta^{-1}\) with
\(\delta\in\operatorname{Aut}A\), the assignments
\[
 (a,1)\longmapsto(\delta(a),1),\qquad(1,t)\longmapsto(1,t)
\]
give an isomorphism \(A\rtimes_\theta C_2\to A\rtimes_{\theta'}C_2\).
Consequently it is sufficient to inspect one representative from every
conjugacy class of \(\{g\in\operatorname{Aut}A:g^2=1\}\).  This set is a
union of conjugacy classes, and GAP computes the complete finite list
`ConjugacyClasses(AutomorphismGroup(A))`; consequently filtering that exact
list by `Order(g) <= 2` neither duplicates an action orbit nor omits one.

For a finite \(2\)-group \(P\), if \(|\operatorname{Aut}P|=|P|\), then
\(\operatorname{Aut}P\) is automatically a \(2\)-group.  Conversely, to test
the requested equal-order \(2\)-group screen, it is enough to compute the
exact order of the complete automorphism group.  AUTPGRP's
`AutomorphismGroupPGroup(P).size` is that exact order; the package returns
the automorphism group of the input pc group (the similarly named `.group`
field is *not* used anywhere below).  See the GAP AUTPGRP manual, sections
on `AutomorphismGroupPGroup` and the meaning of its `size` record component.

The complete exact enumeration by \(C5\_check1.g\) and independently
repeated by `C5_screen.g` gives:

| \(b\) | \(a\) | \(|P(a,b,\theta)|\) | action classes | hits with \(|\operatorname{Aut}P|=|P|\) |
|---:|---:|---:|---:|---:|
| 1 | 7,8,9,10 | 512,1024,2048,4096 | 10 each | 1 each |
| 2 | 6,7,8,9 | 512,1024,2048,4096 | 20 each | 0 each |
| 3 | 5 | 512 | 26 | 0 |
| 3 | 6,7,8 | 1024,2048,4096 | 28 each | 0 |

For each of the four hits in the first row,
`IsomorphismGroups` returns an isomorphism to the displayed \(P_a\).
Since the preceding action representatives form a complete set, there is
no other hit.

It remains to justify the tower assertions for the four hits.  The C4
argument in `aletheia/g14/C4_rev.md` is algebraic: with \(q=2^{a-2}\), it
constructs generators \(\lambda,s,u,v\) of the full automorphism group,
of orders \(4,2,q,2\), with relations
\[
 s\lambda s=\lambda^{-1},\qquad [u,\lambda]=[u,s]=[v,\lambda]=[v,s]=[u,v]=1.
\]
They generate
\[
 \operatorname{Aut}P_a\cong D_8\times C_q\times C_2.
\]
In particular \(P_a\) has class three while this automorphism group has
class two, so \(P_a\not\cong\operatorname{Aut}P_a\).  By the direct-product
automorphism formula in Bidwell–Curran–McCaughan,
“Automorphisms of direct products of finite groups”, Arch. Math. 86
(2006), 481–489,
\[
 \begin{aligned}
 |\operatorname{Aut}(D_8\times C_q\times C_2)|
 &=
 |\operatorname{Aut}D_8|\,
 |\operatorname{Aut}(C_q\times C_2)|\,
 |\operatorname{Hom}(D_8,C_q\times C_2)|\,
 |\operatorname{Hom}(C_q\times C_2,C_2)|\\
 &=8\cdot 2q\cdot16\cdot4=1024q.
 \end{aligned}
\]
Since \(|P_a|=16q\), this is \(64|P_a|\).  Both the first and second steps
are repeated directly in `C5_check2.g`; the first step uses the genuine
pc image
\[
 H:=\operatorname{Image}(\operatorname{IsomorphismPcGroup}
   (\operatorname{AutomorphismGroup}(P))).
\]
Thus the four hits are not fixed points and already grow strictly at their
second automorphism step.

The controls also exclude the principal AUTPGRP trap.  For
\(D_8=\operatorname{DihedralGroup}(8)\), the same genuine conversion gives
an isomorphic group of SmallGroups ID \([8,3]\).  For C4's \(P_4\), it gives
ID \([64,196]\), exactly as required, and its second automorphism group has
order \(4096\).  Therefore no use of `R.group` (the input group) is hidden in
the certificates. \(\square\)

## Computational checks

All scripts use the requested GAP 4.16.1 installation with
`-q -b -o 8g` and `timeout`; they read no research file and use only GAP and
the standard AUTPGRP package.  Actual outputs are saved beside the scripts.

`C5_check1.g`/`C5_check1.out` performs the exhaustive search and records
the first two tower orders for each equal-order hit:

```text
CONTROL D8 |G|=8 |H1|=8 iso=true id=[ 8, 3 ]
F a=7 b=1 |G|=512 actions=10
 HIT j=6 c4=true clG=3 |H1|=512 clH1=2 isoG=false |H2|=32768 p2=true
F a=8 b=1 |G|=1024 actions=10
 HIT j=9 c4=true clG=3 |H1|=1024 clH1=2 isoG=false |H2|=65536 p2=true
F a=9 b=1 |G|=2048 actions=10
 HIT j=9 c4=true clG=3 |H1|=2048 clH1=2 isoG=false |H2|=131072 p2=true
F a=10 b=1 |G|=4096 actions=10
 HIT j=9 c4=true clG=3 |H1|=4096 clH1=2 isoG=false |H2|=262144 p2=true
```

All eight \(b=2,3\) rows in the same transcript have `hits=0`.  The two
controls at the end report

```text
CONTROL P4 H1id=[ 64, 196 ] H1expected=[ 64, 196 ] |H2|=4096
```

`C5_check2.g`/`C5_check2.out` checks the C4 hits independently.  Their
first automorphism groups have class \(2\), rank \(4\), derived subgroup
order \(2\), centres
\([2,2,32]\), \([2,2,64]\), \([2,2,128]\), and
\([2,2,256]\), and second automorphism-group size ratios \(64\).

`C5_screen.g` is the self-contained verifier screen.  It checks the
conjugacy-class counts, every action class, every hit/non-hit, the genuine
first pc automorphism group, the second-step growth, and both required
known-answer controls.  It ran to the single terminal line

```text
SCREEN PASS
```

Its wall time is below the ten-minute limit.

## Relevance

This closes a natural constructive extension of C4 at all four requested
orders: replacing the \(C_2\) bottom factor by \(C_4\) or \(C_8\) gives no
equal-order \(2\)-automorphism candidate, while the only \(b=1\) candidate
at each order is exactly the already-known C4 group and grows by \(64\) at
step two.  Thus future construction should not spend search budget on
these metabelian \(C_{2^a}\times C_{2^b}\)-by-\(C_2\) slices; the next
new equal-order candidate, if one exists at these orders, must use a
different normal abelian subgroup or a quotient having at least rank
three.
