# L3 independent-character construction log (leaf O6)

## Shape

The leaf is the minimum-witness Case-2 branch with
`r=d=1`, `b=2`, and three pairwise-distinct CD characters.  Thus
`W=Omega_1 Z(N)=R<w>`, each `lambda_i` is nonzero, all three have
`lambda_i(w)=1`, and the three commutators `z_i=[w,h_i]` span a central
plane with `z_1+z_2+z_3=0` (additive notation).  For
`B=K_N=I<w>`, the action of a lift `h_i` is the transvection
`b -> b z_i^{lambda_i(b)}`.  The three `H_G/H_N` lines generate a
rank-three elementary section and their common kernel has index eight in
`B`.  In the `q=2` seed, `H_M/H_D` and `H_N/H_D` have order two.

Consequently a candidate needs the quotient shape
`P/D=C4 x C2^2`, a faithful `C2^2`-action on `N^ab`, nonisomorphic but
same-size derived commutator packages in `M,N`, `P` of order at least
8192, equal element-order distributions in the kernels and equal
overgroups `G_1,G_2,G_3`.  The isomorphism `M~N` was approached by
explicit pc relations on the two CD sides, not by an automorphism of `P`.

## Evaluations

The prescribed evaluator was called with timeout 900 for every file
below.  Zero-score rows are failures/timeouts, not mathematical scores.

| file | order | score | result and diagnostic |
|---|---:|---:|---|
| `cand_1.g` | — | 0 | Invalid collector after changing the two nontrivial `b_2,b_3` square relations to the same central plane vector. The pc consistency equations for the exterior commutators require the original complementary square map. |
| `cand_2.g` | — | 0 | Invalid collector when the central commutator `z_1` was lifted to order four. Its use as an outer commutator is coupled to `a^2=z_1` and to the `t`-shear. |
| `cand_3.g` | — | 0 | Invalid collector for the independent square lift `d^2=f`: three exterior conjugates contain `d`, so their square relators must change simultaneously. |
| `cand_4.g` | — | 0 | Coupling `d^2=f` only to the `g_2` square still leaves the `g_3` and `t` square/conjugation checks inconsistent. |
| `cand_5.g` | — | 0 | Coupling all visible top square relators still fails a lower-layer overlap equation; this does not give a pc extension without changing the whole collector. |
| `cand_6.g` | 16384 | 0 | Valid finite p-quotient with a central order-two square of the third lift, but the full 900-second evaluator timed out. Preflight: `P^ab=C2^3 x C4^2`. |
| `cand_7.g` | 4096 | 0 | Relaxed `g_3^2=1` to `g_3^2=b_1`; the 2-quotient collapses to order 4096 and the evaluator failed. It lies below the proved witness bound. |
| `cand_8.g` | 4096 | 0 | Removing the third-lift square relator still collapses to the same order-4096 abelianization and evaluator failure. |
| `cand_9.g` | 8192 | 0 | Relaxing the first-lift square produced `P^ab=C2^3 x C4 x C8`, but the evaluator timed out at 900 seconds. |
| `cand_10.g` | 8192 | **91.428571** | Best. `MNmatch=13/14`, `Gmatch=37/42`. Only the kernel element/class distribution differs (128 vs 192 involution counts); the three explicit overgroups split 2+1 on the same invariant. |
| `cand_11.g` | 8192 | 87.142857 | `MNmatch=11/14`, `Gmatch=13/14`. One odd CD lift repairs action ranks and the elementary centres, but the kernel involution-generated subgroups are still different (1024 vs 256), and exterior involutions concentrate on one line. |
| `cand_12.g` | 8192 | 78.571429 | `MNmatch=9/14`, `Gmatch=37/42`. Distinct commutator planes avoid the obvious common-target descent, but the overgroup derived orders split 128,64,64 and the action on `D Phi(N)/Phi(N)` loses one direction. |

## Structural lesson

1. Independent characters control the CD action but do not control the
   square-root pattern of the three exterior lifts.
2. The odd-lift `q=2` shape can match 13 of 14 kernel invariants while
   still failing on the joint class-size/element-order distribution.
3. Equal abelianization, derived type, Frattini type and elementary
   centre therefore do not imply `M~N` in this branch.
4. Separating `[K_M,M]` from `[K_N,N]` avoids immediate descent but
   destabilises the three overgroup derived packages in the tested pc
   models.
5. A likely YES route must impose the exterior square equation first,
   then build the CD transvections; twisting only central tails is too
   constrained by collector consistency.

## NO-side conditional lemmas

1. **Descent target.** If the common rule has
   `[K_M,M]=[K_N,N]=[K_{G_i},G_i]=J != 1`, then the minimum-witness
   descent F13 closes the branch.  In `cand_10.g` these targets are the
   common plane, explaining why exact M/N and overgroup isomorphism
   would also force descent.
2. **Odd-line root obstruction for the tested local model.** In the
   `cand_10.g`/`cand_11.g` `q=2` coordinate model, the exterior square
   data has a single involution-admissible direction and yields 128
   versus 192 roots in `M,N`.  Changing one lift square without
   simultaneously solving all conjugate-square overlap equations makes
   the pc presentation inconsistent.  This is a model lemma, not yet a
   proof for all O6 witnesses.

No candidate scored 100; the best evaluated candidate is
`lean/L3/yes_leaf_O6/cand_10.g`, score 91.428571.
