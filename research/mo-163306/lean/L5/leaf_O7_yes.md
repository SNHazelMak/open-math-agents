# leaf_O7 YES: L5 witness-construction log

## Forced shape

In Case 2, \(P/D=C_4\times V\), \(V=C_2^2\), with \(N=D\langle t\rangle\),
\(M=D\langle x,y\rangle\).  In O7 we have \((r,d,b,s)=(1,1,2,1)\) and common
CD characters.  Thus \(U=\Omega_1Z(M)=R\langle u\rangle\),
\(W=\Omega_1Z(N)=R\langle w\rangle\), \(S=UW\), and \(V\) must act faithfully on
\(W/R\).  In the full-top residual, \(M,N,G_1,G_2,G_3\) are their own CD tops,
their CD bottoms are \(U,W,R,R,R\), and \(|P|=8192\) or larger.  The open
Case-I cells retain either \(z\in Z=[W,M]\) with a nonconstant CD-value
rank (`zIn`, `not allz`) or \(z\notin Z\); the open Case-II cells are the
L4b decision-list residuals.  A useful candidate must therefore keep a
nontrivial action \( [w,G_v]\) on every line and equal exterior-involution
counts, while making \(M\cong N\) by an exotic, rather than ambient, map.

## Candidate runs

1. `cand_1.g` — score **0** (nonconfluent pc collector). Directly adjoined
   \([11,2]=12\) and the transported \([10,4]=12\). The Hall-Witt closure
   conflicts with the existing class-four relations.
2. `cand_2.g` — score **0** (nonconfluent pc collector). Removing the
   transported relation leaves \([11,2]=12\) inconsistent with the
   lower collector; the attempted line action cannot be a single central
   tail.
3. `cand_3.g` — score **20**, order 4096. Full fp presentation with the
   y-action on central generator 12. Collection identifies the tail and
   collapses one half of the intended stem; below the proved minimum
   immediately rejects it.
4. `cand_4.g` — score **0** (nonconfluent pc collector). Replacing 12 by a
   fresh central tail 14 does not supply the required companion
   commutator with \( [5,1]\).
5. `cand_5.g` — score **0** (nonconfluent pc collector). Adding
   \([7,5]=14\) as the Hall-Witt companion is still incomplete against the
   square/commutator identities of generators 5 and 12.
6. `cand_6.g` — score **89.28571428571429**; order 8192,
   `MNmatch=1`, `Gmatch=0.7619047619047619`.  This is the full fp-stem
   best. All 14 inspected kernel invariants agree and the middle kernels
   have the expected derived order 16. For the best marking,
   overgroups 1 and 3 agree on all 14 invariants, while the middle one
   differs in five: its centre grows from 4 to 8 and its square-root count
   is 416 versus 256. In the notation \(W=R\langle w\rangle\), that line
   still fixes the entire \(W/R\) coset, exactly the 2+1 exterior-root
   split forbidden by Lemma C. The fresh tail is killed as an independent
   direction by collection.
7. `cand_7.g` — score **20**, order 2048. Assigning the direct y-tail to
   central generator 10 makes the Hall-Witt consequences kill two
   stem directions.
8. `cand_8.g` — score **20**, order 4096. Assigning it to generator 13
   preserves one more stem direction, but the same mechanism still
   collapses below the minimum.
9. `cand_9.g` — score **68.92857142857143**, order 16384,
   `MNmatch=0.7142857142857`, `Gmatch=0.5952380952380952`. A new order-four
   cocycle \(14^2=15\) survives, but the relation \([5,2]=14\) is one-sided
   under the intended kernel map. Kernels split on five invariants and the
   exceptional line still has twice the fixed elementary-centre.
10. `cand_10.g` — score **85**, order 16384,
    `MNmatch=0.9285714285714`, `Gmatch=0.7380952380952`. Transporting
    \([5,2]=14\) to \([5,4]=14\) repairs almost all kernel invariants, but
    the missing one is the class-size/element-order histogram. The three
    centre orders are 8,16,8 and square-root counts 512,832,512; the
    middle overgroup still has \(C_W(G_2)=W\), so all faithful-action
    requirements fail.

## Structural lesson

1. A legal O7 candidate needs one faithful \(V=C_2^2\) action on \(W/R\):
   the values \([w,x],[w,y],[w,xy]\) must be the three nonzero vectors.
2. In the stem above, \(w=5^2[5,x]\) modulo \(R\); the first-order relations
   make \([w,y]=1\).
3. A direct central correction to \([w,y]\) is not pc-independent: Hall-Witt
   forces a companion lower commutator, and in the trials that companion
   either collapsed the central tail or broke \(M\cong N\).
4. An equal-kernel-invariant pair can therefore coexist with the precise
   2+1 defect: centre 4,8,4 and root counts 256,416,256 (`cand_6`).
5. Future YES work must build the three line actions symmetrically from
   the outset (or use a genuine 3-cycle), not repair one fixed line after
   fixing the kernel isomorphism.

## NO-side lemmas

- **Full-top line action.** In the O7 Case-I full-top shape,
  \(C_W(G_v)=R\) for all three lines \(v\). Indeed
  \(B(G_v)=C_W(G_v)\), the \(G_v\) are isomorphic, and \(r=d=1\);
  hence a line with \(w\in Z(G_v)\) would give \(B(G_v)=W\), while the
  other lines have \(B(G_v)=R\), a contradiction.
- **Exterior-root consequence.** If \(w\in Z(G_v)\) but
  \(C_W(G_{v'})=R\) for another line, the involution-balance orbit through
  \(w\) has twice the fixed-line count (the verified \(256,416,256\)
  control is one manifestation). This violates Lemma C's equal exterior
  involution counts.
