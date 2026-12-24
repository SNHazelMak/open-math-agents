# L9b adversarial review — `leaf_O4_strictEven_partialOne`

**Verdict: `no_proof`.** The whole leaf remains open. The draft itself says this, closes none
of the five L7 residual cells, and therefore does not justify deleting the `sorry` in
`Skeleton.lean`. Its local lemmas and refinements are mostly sound, but neither Lemma S,
Corollary S2, nor Lemma P supplies a common descent rule on the three line groups.

## Mechanical screen

I reran the submitted
`leaf_O4_strictEven_partialOne_b_shear.g` under the documented GAP 4.16.1 entry point. It
exited normally and reported `pairs tested 384 failures 0`.

I additionally used independent exhaustive small tests:

* Lemma S and its fixed-space claim: all invertible binary actions of dimensions 3 and 4,
  20,160 admissible ordered pairs, with zero failures; 20,160 direct-sum plane triples and
  181,440 invariant-subspace checks also passed.
* Lemma T's index-two normal-action core: 52,802 triples
  \((G,C,C_0)\) from all 2-groups of orders at most 64, with \(C\) abelian, \(C_0\triangleleft G\),
  \(C_0<C\), and \([C:C_0]=2\); zero failures of \([C,G]\le C_0\).
* Lemma P's fixed-line core: 1,932 pairs of commuting involutions in dimensions 3 and 4, with
  two distinct fixed hyperplanes, all satisfying that the image of \(q\)'s fixed hyperplane
  under \(d-1\) equals the full \(d-1\) image; zero failures.

These are controls on the claimed local algebra. In particular, none searches for or certifies
a witness, and the last two tests do not replace the ambient-group hypotheses.

## Citation and hypothesis audit

No prohibited item from `aletheia/CONTEXT.md` is used: in particular not Lemma FF, CJ1, C8,
H8.4, raw-square lift-independence, unconditional class-3 power descent, complementary-plane
lifting, or the rejected r12 statements. The standing formulas
\([C:C_0]=2\), \(C_B(C_0)=I\), and, for \(a>1\), \(C_C(T)=IW\), as well as the
`G_i`-isomorphism hypotheses, are available in the accepted L7 setup. The isomorphism
observations used for line comparison therefore do not invoke an untransportable copy of
\(N\).

The L7 residual list is reproduced correctly:

* `aOne_alpha_eps0_elem`;
* `aOne_alpha_eps1_elem`;
* `aLarge_n2_derived2`;
* `aLarge_nMore_tight`;
* `aLarge_nMore_slack`.

## Proof audit

**Lemma T.** Correct. Since \(C/C_0\) has order two, \(N\) acts trivially on it, so
\([C,N]\le C_0\). The standing inclusion \([B,M]\le[B,P]\le T\), followed by
\(f([B,M])=[C,N]\), gives exactly the displayed intersections. At \(a=1\), \(T=I\), and
the stated triviality modulo \(f(I)\) follows.

**Lemma S.** Correct. The equivariance is justified by \([B,N]\le I\) and \(I\le C_C(C)\):
if \(x\) has \(\epsilon(x)=1\), then \(y_i^x=y_i+z_i\) and \(z_i^x=z_i\). A nonzero
\(x\)-invariant subspace of a two-dimensional unipotent module over \(\mathbf F_2\) contains
a nonzero fixed vector. Thus a nonzero \(P_i\cap P_j\) would give a common vector in the
distinct fixed lines \(\langle z_i\rangle\) and \(\langle z_j\rangle\). Consequently
\(P_1\cap P_2=0\), the sum is direct, and the fixed space on the direct sum is the plane
\(\langle z_1,z_2\rangle=\Pi\).

**Corollary S2.** The argument is repairable without new assumptions. Every \(G_i\)-isomorphism
maps its unique CD member \(C\) to \(C\), so \([C,G_i]\) has constant order. The intersections
\([C,N]\cap P_i\) are therefore of constant order. They are invariant under the displayed shear,
and their only possibilities are \(0\), \(\langle z_i\rangle\), or \(P_i\). Also
\((N-1)P_i=\langle z_i\rangle\), Lemma T and
\([C,N]\not\le I\) give \((b_i-1)[C,N]=\langle z_i\rangle\), and \((b_i-1)P_i=0\);
hence the formula
\([C,G_i,G_i]=\Psi+\langle z_i\rangle\). Equal orders force
\(\Pi\le\Psi\) or \(\Pi\cap\Psi=0\): a one-line intersection would make exactly one of
the three sums smaller.

The crucial point is acknowledged by the draft: this does **not** give
\([B,M,M]=\Psi\) as an ambient subgroup. Hence the `Psi_in` branch has no proved common
descent object, and `Psi_out` is untouched. The refinement is valid, not a closure.

**Lemma P.** The proof is sound on its stated `aLarge_n2_derived2` sub-branch \((\beta)\).
Transport of \(C_B(C_0)=I\) gives
\(f(I)=C_C(\widetilde Y)=I^qW\), so \([I:I^q]=2\). Since an odd \(q\) moves \(U\),
\(I^q\ne U\), and with the other Klein generator \(d\), restriction to the hyperplane \(I^q\)
has the same nonzero line image \(\langle p\rangle\) as \(d-1\) on \(I\). Thus
\(f(\langle p\rangle)=\langle p\rangle\).

However, the candidate
\(J(X)=[Z_2(X)\cap A_X,X]\) is not shown to equal \(\langle p\rangle\) in the line groups.
Therefore even the \((\beta)\) branch is not closed. The \((\alpha)\) and \((\gamma)\)
branches remain completely open.

## Cell accounting

| Residual cell | Review result |
|---|---|
| `aOne_alpha_eps0_elem` | open; Lemma T only |
| `aOne_alpha_eps1_elem` | open; refined into `Psi_in` and `Psi_out`, with \( \kappa\in\{0,1,2\}\) |
| `aLarge_n2_derived2` | open; refined into \((\alpha),(\beta),(\gamma)\); \((\beta)\) stops at an unproved line-recognition step |
| `aLarge_nMore_tight` | open |
| `aLarge_nMore_slack` | open |

**Closed subbranches: none.** The splitting is exhaustive within the named cases, but every
resulting branch remains open. The leaf fails the round's whole-leaf criterion.
