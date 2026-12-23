# L3 O1 YES search

## Shape

Use the minimum-witness plane transport data, but allow a larger, non-minimal
ambient group.  Let \(A=H_D\), \(C=K_D=K_MK_N\), and \(I=K_M\cap K_N\).
Then \(C\) is elementary, \(S=\Omega_1Z(D)=UW\), and \(U/R,W/R\) are planes.
The marked quotient has \(M= D\langle x_4,x_5\rangle\), \(N=D\langle x_1\rangle\),
and \(P/D\simeq C_4\times C_2^2\); \(x_1^2\in H_N\setminus D\).  The three
overgroups are \(N\langle x_4\rangle,N\langle x_5\rangle,N\langle x_4x_5\rangle\).
The exterior \(x_4,x_5\) act transitively on the three line directions, while
the two pencils force
\([W/R,x_4]\), \([W/R,x_5]\) to be independent inside \(R\); the dual pencil acts
on \(U/R\).  Thus \(H_M N=P\), \([H_ND:D]=2\), and the three marked overgroups
have the same CD profile and equal invariants.  This is the O1 shape; the
remaining job is an exotic \(M\simeq N\), not more overgroup symmetry.

## Evaluations

Scores below are either the standard evaluator score or, for the order
\(2^{21}\) model above its \(d(P)\le5\) search cap, the original O1 marked check
(`L2/yes_leaf_O1/check.g`, C start 8).  The marked check uses the same 14
invariants and exact-isomorphism gate, but only the prescribed O1 marking.

1. `yes_leaf_O1/cand_1.g`: standard 10 (evaluator rejects \(d(P)=8\)); marked
   **93.57**, \(2^{21}\).  Reuses L2 cand 6.  MN 12/14 and all three
   overgroups have matching profiles.  The two misses are the centralizer
   abelianizations and conjugacy-class distributions:
   \(C_M(M')^{ab}\simeq C_2^{12}\), but
   \(C_N(N')^{ab}\simeq C_2^{12}\times C_4\); equivalently \(x_3^2=x_{10}\)
   survives only on the cyclic-kernel side.
2. `cand_2.g`: score 0; adding a fresh pc commutator violates confluence.
3. `cand_3.g`: score 0; same collector obstruction.
4. `cand_4.g`: score 0; same collector obstruction.
5. `cand_5.g`: score 0; same collector obstruction.
6. `cand_6.g`: standard 10; marked 93.57.  The attempted private-coordinate
   change is collector-equivalent to cand 1 and does not move the centralizer.
7. `cand_7.g`: standard 10; marked 93.57.  Same diagnostic.
8. `cand_8.g`: score 0; changing the square of the cyclic-lift generator is
   inconsistent with its collector/conjugation relations.
9. `cand_9.g`: standard 10; marked 93.57.  Twisting its square by the existing
   central generator again leaves the distinguished \(C_4\) summand intact.
10. `cand_10.g`: score 0; removing the required power relation does not give a
    consistent polycyclic collector.
11. `cand_11.g`: standard 10, order \(2^{18}\); still \(d(P)>5\).  Killing
    generator 10 destroys too much of the cyclic-kernel bookkeeping and is
    not a repair of the marked symmetry.
12. `cand_12.g`: standard 10, order \(2^{19}\); still \(d(P)>5\).  Quotienting
    the old asymmetric central centralizers collapses the intended CD planes.
13–18. `cand_13.g` through `cand_18.g`: attempted direct commutators killing the
    surviving \(x_{10}\) in \(C_N(N')\) all fail confluence.  They were not run
    through the full evaluator after the collector rejected them.
19. `cand_19.g`: marked **71.07**, order \(2^{18}\).  Post-quotienting
    \([x_6,x_3]x_{10}^{-1}\) removes the \(C_4\), but its normal closure kills
    three more centralizers/series invariants, and MN falls to 5/14.  This shows
    the surviving square is tied to the CD module rather than an isolated
    cosmetic relation.

No candidate reached 100, so the run does not answer YES.

## Five structural lessons

1. O1 already permits a model with all three overgroups invariant-identical;
   the obstruction has moved entirely to \(M\simeq N\).
2. In the best model \(M,N\) agree in 12/14 invariants; only
   \(C_X(X')^{ab}\) and conjugacy statistics disagree.
3. The mismatch is an order-four square in \(C_N(N')\) whose cyclic-kernel
   lift has no counterpart in \(C_M(M')\).
4. Forcing that square to lie in a centralizer commutator collapses the
   CD-module normal closure; it is not an optional nuisance relation.
5. A usable repair must transport the distinguished square together with its
   action module, probably by an exotic kernel isomorphism; local relator
   tweaks cannot equalise only the scalar summand.

## NO-side lemmas

- From L2 (already reviewed, not newly proved here): in O1/O5, if all
  forward \(f\)-iterates of \(S_D\) stay in \(D\), the stable chain has at
  least three strict growth steps; hence \([A:C]\ge4096\) and, in O1,
  \(|P|\ge2^{25}\).  The proof sketch is in `L2/leaf_O1_yes.md`.
- Search-specific, non-citable as a general lemma: in a two-pencilled
  commuting-atom realization with \(h^2\) equal to the cyclic private
  generator, either \(h^2\) survives in \(C_N(N')^{ab}\) and separates
  kernels, or killing it normally collapses the CD top.  The best direct
  quotient changes the marked MN score from 12/14 to 5/14.
