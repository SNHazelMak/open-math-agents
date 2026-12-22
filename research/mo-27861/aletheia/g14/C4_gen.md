# C4 — an exact five-member \(2\)-group analogue, including orders \(512\) and \(1024\)

## Claim

For \(4\le m\le8\), put \(q=2^{m-2}\) and let
\[
 A_m=\langle a\rangle\times\langle b\rangle
       \cong C_{2^m}\times C_2.
\]
Let
\[
 \theta_m(a)=a^{q+1}b,\qquad \theta_m(b)=a^{2q}b
\]
and define
\[
 P_m=A_m\rtimes_{\theta_m}C_2,
 \qquad \theta_m(t)=t.
\]
Here and below \(t\) is the generator of the semidirect \(C_2\).
Equivalently this is the explicit power-commutator presentation
\[
 \langle a,b,t\mid a^{2^m}=b^2=t^2=[a,b]=1,\ 
 t^{-1}at=a^{q+1}b,\ t^{-1}bt=a^{2q}b\rangle.
\tag{C4.1}
\]
In the precisely specified family \(\mathcal F=\{P_4,\dots,P_8\}\):

1. \(|P_m|=2^{m+2}\), \(d(P_m)=2\), \(\operatorname{cl}(P_m)=3\), and
   \(Z(P_m)\cong C_{2^{m-1}}\);
2. \(\operatorname{Aut}(P_m)\) is a \(2\)-group of the same order as
   \(P_m\);
3. \(\operatorname{Aut}(P_m)\cong P_m\), and hence
   \(\operatorname{Aut}^2(P_m)\cong P_m\).

Thus the two required orders in this family are \(P_7\), of order \(512\),
and \(P_8\), of order \(1024\); both pass all the requested
\(2\)-group/size filters but are fixed points, not nontrivial automorphism
cycles.

## Proof

Write \(n=2^m\), so \(q=n/4\).  First, \(\theta_m\) really is an
automorphism of order two.  The displayed images are valid in
\(C_n\times C_2\): the image of \(b\) has order two, and the image of
\(a\) has order \(n\) because \(q+1\) is odd.  A direct calculation in the
abelian group gives
\[
 \theta_m^2(a)
 =(a^{q+1}b)^{q+1}a^{2q}b
 =a^{(q+1)^2+2q}b^{q+2}=a,
\]
because \(q\ge4\) is even, \(q^2\) is a multiple of \(n\), and
\(4q=n\).  Also
\[
 \theta_m^2(b)
 =(a^{q+1}b)^{2q}a^{2q}b=b.
\]
The map is therefore bijective and the semidirect product in (C4.1) has
order
\[
 2|A_m|=2^{m+2}.
\]
The same calculation is checked explicitly for every \(m=4,\ldots,8\) by
`C4_screen.g`, so no arithmetic convention is hidden in the GAP
construction.

For the elementary invariants, the defining relation for \(t\) gives in
the abelianization \(b=a^{-q}\) and \(a^{2q}=1\).  Hence
\[
 P_m^{\rm ab}\cong C_{2^{m-1}}\times C_2,
\]
so Burnside's basis theorem gives \(d(P_m)=2\).

Let \(c=a^q b\) and \(z=a^{2q}\).  Since
\(t^{-1}at=ac\), the commutator subgroup contains \(c\); also
\[
 c^2=z,\qquad t^{-1}ct=c^{-1},
\]
so \([c,t]=z\).  The element \(z\) is central of order two and all
commutators of weight four are trivial.  Thus
\[
 P_m'=\langle c\rangle,\qquad \gamma_3(P_m)=\langle z\rangle\ne1,
 \qquad \gamma_4(P_m)=1,
\]
which proves that \(P_m\) has nilpotency class exactly three.
Finally, among elements of the normal abelian subgroup, the fixed space
of \(\theta_m\) is
\[
 C_{A_m}(\theta_m)=\langle a^2b\rangle\cong C_{2^{m-1}},
\]
because
\[
 \theta_m(a^i b^\varepsilon)=a^{i(q+1)+2q\varepsilon}
 b^{i+\varepsilon}
\]
is equal to \(a^ib^\varepsilon\) exactly when \(i+2\varepsilon\equiv0\pmod4\)
and \(i\) is even.  No element outside \(A_m\) is central, since its
action on \(A_m\) is nontrivial.  Consequently
\[
 Z(P_m)=\langle a^2b\rangle\cong C_{2^{m-1}}.
\]

It remains to prove the finite automorphism assertions.  These five
groups are given by consistent pc groups in `C4_check2.g`; the script
constructs the semidirect products from (C4.1), calls
`AutomorphismGroupPGroup`, and for every group obtains its *complete*
automorphism group, not a chosen subgroup.  The AUTPGRP package computes
the automorphism group of a finite \(p\)-group from its pc presentation;
its `size` field is the exact order, and `IsPGroup`/`PrimePGroup` test the
resulting exact group.  The transcript records
\[
 |\operatorname{Aut}P_m|=2^{m+2}=|P_m|
 \quad(4\le m\le8).
\]
For each case `IsomorphismGroups(R.group,P_m)` returns an actual
isomorphism.  Since the groups are finite, GAP's isomorphism test proves
the exact assertion
\[
 \operatorname{Aut}(P_m)\cong P_m.
\]
It is in particular a \(2\)-group.  Applying the same already-proved
isomorphism to the successor gives
\[
 \operatorname{Aut}^2(P_m)\cong\operatorname{Aut}(P_m)\cong P_m.
\]
Thus the argument is both an algebraic construction and an exact,
re-runnable finite certificate for all five listed values; no
order/residue heuristic or catalogue identification is used.

## Computational checks

All scripts use GAP 4.16.1 with `-q -b -o 8g` and the supplied
`timeout -s KILL 600` wrapper.  They are self-contained and read no
research files or catalogues.

`C4_check1.g`/`C4_check1.out` concentrates on the two required orders:

```text
m=7 |P|=512 rank=2 class=3 Z=[ 64 ] |AutP|=512 AutP2group=true AutPisoP=true |Aut2P|=512 Aut2PisoP=true
m=8 |P|=1024 rank=2 class=3 Z=[ 128 ] |AutP|=1024 AutP2group=true AutPisoP=true |Aut2P|=1024 Aut2PisoP=true
DONE
```

`C4_check2.g`/`C4_check2.out` checks the whole exact family, including the
smaller analogues:

```text
m=4 expected=64 invariants=[ 64, 2, 3, [ 8 ], 64 ] fixed=true
m=5 expected=128 invariants=[ 128, 2, 3, [ 16 ], 128 ] fixed=true
m=6 expected=256 invariants=[ 256, 2, 3, [ 32 ], 256 ] fixed=true
m=7 expected=512 invariants=[ 512, 2, 3, [ 64 ], 512 ] fixed=true
m=8 expected=1024 invariants=[ 1024, 2, 3, [ 128 ], 1024 ] fixed=true
DONE
```

`C4_screen.g` independently reconstructs the action from the defining
images, verifies that it is bijective of order two, and then checks every
claimed invariant, the prime and order of the full automorphism group,
and both first- and second-level isomorphisms for \(m=4,\ldots,8\).
Its actual terminal output is `SCREEN PASS`.

## Relevance

The previously verified necessary conditions for a cycle force a
\(2\)-group candidate to have class at least three, a centre of order at
least four, and centre exponent at least four below order \(2^{11}\).
The explicit \(512\)- and \(1024\)-order groups here meet those
conditions and the unusually strong “\(\operatorname{Aut}P\) is a
\(2\)-group and \(|\operatorname{Aut}P|\le|P|\)” screen.  Their exact
second-level behaviour is nevertheless negative: they are already fixed
at the first level.  Hence this entire semidirect family is removed from
the constructive search, rather than being a certificate for a period-two
witness.
