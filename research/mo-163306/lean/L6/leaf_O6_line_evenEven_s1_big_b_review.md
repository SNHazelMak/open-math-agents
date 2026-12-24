# L6 review: `leaf_O6_line_evenEven_s1_big_b`

**Verdict: major.** The intersection invariant and the two small
exclusions are valid, but the draft does not close the leaf. It explicitly
leaves all residual cells open, and an important claimed equality in the
`Sat*` transport is not proved.

## Mechanical screen

I ran `o6big_b_lemmaJ.g` with the installed GAP 4.16.1. It completed with
code 0 and every assertion passed. Its output was:

- `s1`: `(n_E,n_out)=(2,4),(1,1),(2,4)`, with
  `|J|=256,1024,256` and `|A|=1024`;
- `s2`: `(n_E,n_out)=(2,4),(1,1),(1,1)`, with
  `|J|=128,512,512` and `|A|=512`.

In particular the script checks Lemma J's containment/equality criterion,
and in the `n_E=1` case checks that every outside representative is in
`H` or `E`. The controls have `[D:A]=2`, so this is a local test only, as
the draft says; it is not a witness test for the leaf. No further GAP
script is present in the draft. Direct enumeration on these controls also
confirms the claimed `n_E` patterns. The abstract `n_E` table used here
was already mechanically checked in the L5 review.

## Sources

The draft's inputs are allowed. Lemma CD, the `n_E` table, the line
package, and `P/A ≅ Y × C2² × C4` come from reviewed L3, L4b, and L5
material. I found no reliance on an item in the `CONTEXT.md` do-not-cite
list. The newer statements are Lemmas J, J2, J3, S, and their corollaries.
The draft does not invoke the explicitly forbidden r12 results.

## Lemma J and the two valid closures

Lemma J is correct:

- an inside member has dual `A⟨g⟩`, where `g` is the corresponding
  rank-one element of `H_v/A`;
- two different rank-one elements give intersection `A`;
- with only the one inside member, the dual is `H`;
- an outside member has dual not containing `A`, because otherwise its
  representative would lie in `C_{G_v}(A)=E`.

Thus the asserted strict-drop criteria hold. In particular the GAP
printouts agree with, but do not replace, the proof.

Lemma J2(a) is also correct: under an isomorphism, equal order and the
containment `J(G_w) ≤ A` force equality, hence zero outside count and equal
inside count. The `n_E(w)=1` branch is valid as far as it goes. An
outside representative must lie in `H`: the other two `H_v/A` cosets
have rank two on `E`, whereas a member of order `2|B_w|` has fixed
codimension at most two. The centralizer index is two by Lemma CD, and
isomorphism transport gives

`C_{G_w}(A') = φ(E)`, so `φ(E)=B⟨c⟩`.

The single `cB`-coset argument is consequently sound, as is the bound
`n_out(w)≤2`. It follows that:

1. `n_E(0)=3`, `n_out(0)=0`, and some `n_E(l)=2` is impossible;
2. with `n_out(0)=0`, an `n_E(l)=1` line cannot have three or more
   outside members.

These are the only whole sub-cell closures established in this draft
(besides the L5-accepted `imgMixed` zero-outside case, which should not be
counted twice).

## Mixed refinement

The `imgMixed` count difference is valid:

`n_out(i)=n_out(0)+1=n_out(j)+1`.

Lemma J2 therefore gives a real refinement into the stated (M-a) and
(M-b) patterns. The rigid (M-a) consequences that follow from transporting
`A`, `E`, `B`, the rank-one coset, and the two minimal members are
consistent with the L5 facts. Neither sub-case contains a contradiction,
however, and the draft correctly labels both OPEN.

## Lemma S and `Sat*`

The identification

`A=J(G_v)`, `E=C_{G_v}(A)`,

and the square-subgroup argument identifying

`H/A = (G_v/A)^2 ∩ (H_v/A) = ⟨ē⟩`

are valid in the `Sat*` hypotheses. The subsequent transport of `H`, `B`,
`B_v`, `h_v^*A`, `C_v^*`, the commutator lines `⟨z_v⟩` and `⟨a⟩`, and
`T_N=[B,G_v]` follows from the reviewed line package. Corollary S1 and the
fixed-space transport in Corollary S3 are consequently reasonable and do
not contain the contradiction needed for closure.

There is, however, a substantive gap in Corollary S2. The proof observes
that an isomorphism `φ:G_v→G_w` maps `G_v/A` to `G_w/A` while preserving
rank on `E`. It does **not** prove that `φ(N/A)=N/A`. Indeed, the draft's
own final residual statement permits

`φ(N/H) = {n h_l^{ψ(n)} : n∈N/H}`.

On that graph, the natural rank invariance compares the `h_v` coset
against a character-twisted subset, not necessarily against the common
`(N/A)h_w` coset. Thus the asserted equality

`#{n∈N/A : dim(⟨z_v⟩+[E,n])=r}`

for all three lines does not follow. The rank calculations themselves are
useful, but Corollary S2 needs a proof that the isomorphism preserves the
ungraded `N/A` subset (or an argument incorporating the graph character).
The draft supplies neither.

The final `Sat*` line "`φ(N/H)=...`" is only a parametrization of the
remaining possibility. It is not a contradiction or closure.

## Exhaustiveness and disposition

The refinement is exhaustive once the L5 `imgMixed`/`imgEven` split is
assumed. The following required cells remain open:

- imgMixed.extra (M-a);
- imgMixed.extra (M-b);
- imgEven.Sat*;
- imgEven.nonSat (N0.1);
- imgEven.nonSat (N0.2);
- imgEven.nonSat (N1).

The two valid J3 exclusions remove proper sub-cases of `imgEven.nonSat`,
but do not remove N0.1, N0.2, or N1. Therefore the leaf is not closed.

**Closed subbranches:** `imgEven.nonSat`: `n_out(0)=0`, `n_E(0)=3`, with
some `n_E(l)=2`; and `imgEven.nonSat`: `n_out(0)=0`, `n_E(l)=1`, and
`n_out(l)≥3`.

**Still open:** all residual cells listed in §6 of the draft, with the
additional caveat that Corollary S2 is not proved as written.
