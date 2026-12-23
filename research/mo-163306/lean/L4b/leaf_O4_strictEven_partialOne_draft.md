# L4b, `leaf_O4_strictEven_partialOne`: refined split (NOT CLOSED)

**Status.** The leaf is **not proved**. This round adds a new rigorous and
exhaustive split of the L4 sub-branch `aOne` (a = 1) into **α** and **β**,
proves a block of structure lemmas in each, and records what is still missing.
`aLarge` (a ≥ 2) is unchanged from L4. Nothing here cites anything from the
do-not-cite lists of `aletheia/CONTEXT.md`. Nothing uses L3 §9 (the L3 review
says not to import it).

Builds on: `lean/L4/leaf_O4_strictEven_partialOne_draft.md` (the "L4 draft"),
§§1–5. Those lemmas are inherited and are re-verified only where used.

## 0. Setting (recalled)

The minimum witness has b = 1, is in the plane case MN = P, has s = 1, strict
weight m(P) = 4m(D), j = 2 and e ≥ 8. Also 2a < e (so n := e/(2a) > 1) and
k = 1, so the CD lattices are singletons: H = B, J = C, X = I. This is the leaf
hypothesis `row : 2*a < e ∧ k = 1 ∧ singletonTops`.

Notation (as in the L4 draft):

- T = B∩D, C0 = C∩D, I = B∩C.
- Indices: [B:T] = 4, [T:I] = a, [B:I] = [C:I] = 4a, [C:C0] = 2, [C0:I] = 2a.
- C_P(B) = B, C_P(C) = C, C_P(I) = BC, Z(BC) = I, [B,P] ≤ T.
- w ∈ C∖B is the fixed element of L4 §1. b ↦ [b,w] has kernel T and image
  Z with |Z| = 4 and Z ≤ R ≤ Z(P). C_P(w) = N.
- U = Ω1Z(M), W = Ω1Z(N), R = Ω1Z(P), with [U:R] = [W:R] = 2, W ≤ D and U ≤ I.
- Q = P/BC (order 2n) acts faithfully on I (L4 §2).

**Descent rule (used throughout).** To contradict minimality we need **one and
the same** subgroup S ≤ P, normal in all five groups M, N, G_1, G_2, G_3, with
equal weights in all five. An f-image or an isomorphic copy is not enough.

## 1. The new split of `aOne`

Assume a = 1. By L4 §4: T = I, C0 = IW, M/I = B/I × D/I, P/B ≅ N/I,
P/C ≅ M/IW, and N/C ≅ M/B ≅ D/I ≅ Q.

**Equal centre orders.** The witness hypotheses are M ≅ N and
G1 ≅ G2 ≅ G3 (CONTEXT.md, Problem). Hence |Z(M)| = |Z(N)| and
|Z(G1)| = |Z(G2)| = |Z(G3)|. Also G_v = N⟨b_v⟩ with b_v ∈ B∖I, because
B∩N = B∩D = T = I and so B/I ≅ P/N. Here b1, b2 and b3 = b1b2 are the three
nontrivial cosets.

**Lemma 1.1.** Z(M) ≤ I and Z(P) ≤ I. Z(N) ≤ C, and Z(N) ∩ I = Z(P), so
Z(N)/Z(P) embeds in C/I. Hence [Z(N):Z(P)] ∈ {2,4}. Moreover
Z(G_v) = C_{Z(N)}(b_v) for each v.

*Proof.*

- Z(M) ≤ C_P(B) = B, and w ∈ W ≤ D ≤ M, so Z(M) ≤ C_B(w) = T = I
  (the kernel of b ↦ [b,w] is T, and T = I since a = 1).
- Z(P) ≤ C_P(B) ∩ C_P(C) = B ∩ C = I.
- Z(G_v) ≤ C_P(C) = C ≤ N, so Z(G_v) = Z(N) ∩ C_P(b_v).
- Z(N) ≤ C_P(C) = C, because C ≤ N is abelian and self-centralizing.
- Z(N) ∩ I = C_I(N) = C_I(NB) = Z(P) ∩ I. Here B centralizes I and NB = P.
  Also Z(P) ≤ C_P(B) ∩ C_P(C) = B ∩ C = I. So Z(N) ∩ I = Z(P), and
  Z(N)/Z(P) ↪ C/I (order 4).
- W ≤ Z(N) and W ⊄ I (since C0 = IW ≠ I), so the index is ≥ 2. ∎

The split is therefore exhaustive:

- **α:** [Z(N):Z(P)] = 2. Then Z(N) = Z(P)W, so Z(N)I = C0.
- **β:** [Z(N):Z(P)] = 4. Then Z(N)I = C, i.e. Z(N) = Z(P)⟨w, c0⟩ for
  some c0 ∈ Z(N) ∩ (C∖C0). (w ∈ W ≤ Z(N).)

## 2. The pairing lemma (both α and β)

Coordinates: B/I = ⟨b1, b2⟩ and C/I = ⟨w, c⟩. Put z_i = [w,b_i] ∈ Z ≤ R and
y_i = [c,b_i] ∈ I.

**Lemma 2.1 (generic).** Let B ≠ C be abelian, normal and self-centralizing in a
2-group P, with I = B∩C and [B,P] ≤ I. Then for every x ∈ P:
[C,x] ≤ I ⟺ x centralizes [B,C].

*Proof.*

- (⇒) Let x ∈ P with [C,x] ≤ I, and take c ∈ C, b ∈ B. Then b^x = b·i with
  i ∈ I, and c^x = c·i' with i' ∈ I. Hence
  [c,b]^x = [c·i', b·i] = [c,b], because I is central in BC and [c,b] ∈ I.
  So x centralizes every generator [c,b] of [B,C]. ([B,C] ≤ I is central in
  BC, so c ↦ [c,b] is a homomorphism.)
- (⇐) Since [B,C] ≤ I ≤ Z(BC), the map c ↦ ([c,b])_b is a homomorphism
  C → Hom(B/I, I) with kernel C_C(B) = I. Suppose x centralizes [B,C]. For
  c ∈ C and b ∈ B: [c^x, b^x] = [c,b]^x = [c,b]. Since b^x ∈ bI and I is
  central, [c^x, b] = [c,b]. So c^x c^{-1} ∈ C_C(B) = I. ∎

GAP screen S1 (§6) confirms this on all non-abelian groups of order 32 and
64: **0 failures**.

**Definition (ε).** For x ∈ N, define ε(x) ∈ F2 by c^x ≡ c·w^{ε(x)} mod I.
This is well defined: [C,P] ≤ C0 = IW (C/C0 has order 2) and w^x ∈ W ⊆ wI... more precisely W = R⟨w⟩, so P acts on C/I fixing wI, and [B,P] ≤ T = I. Then
y_i^x = y_i z_i^{ε(x)}, and by Lemma 2.1, ε(x) = 0 ⟺ x centralizes [B,C].
ε : N → F2 is a homomorphism.

## 3. Sub-branch β: proved structure

Assume β, with Z(N) = Z(P)⟨w, c0⟩ and c0 ∈ C∖C0.

**Lemma 3.1.** ε ≡ 0, i.e. [C,N] ≤ I.

*Proof.* C = I⟨w, c0⟩ with w and c0 central in N, and I ⊴ P. So
[C,N] = [I,N] ≤ I. ∎

**Lemma 3.2.** [B,C] ≤ Z(P). More generally, [B,Z(N)] ≤ Z(P).

*Proof.* Let z ∈ Z(N), b ∈ B and x ∈ N. Then b^x = b·t with
t ∈ [B,P] ≤ I ≤ N. So [b,z]^x = [b·t, z] = [b,z]^t·[t,z] = [b,z], because
[b,z] ∈ B is abelian and t ∈ N commutes with z. So [b,z] ∈ C_B(N). B is
abelian, so it is also centralized by B, and BN = P gives [b,z] ∈ Z(P).
Since C = I·Z(N) and [B,I] = 1, [B,C] = [B,Z(N)]. ∎

(GAP screen S2 confirms the generic form "[B,Z(N)] ≤ Z(P)" whenever
BN = P and [B,P] ≤ B∩N: **0 failures**.)

**Lemma 3.3.** For each v ∈ {1,2,3}, Z(G_v) = Z(P).

*Proof.*

- By Lemma 1.1, Z(G_v) = C_{Z(N)}(b_v) ⊇ Z(P).
- Define ψ_v : Z(N) → Z(P) by z ↦ [z,b_v]. By Lemma 3.2 the values are
  central, so [zz',b] = [z,b]^{z'}[z',b] = [z,b][z',b], and ψ_v is a
  homomorphism. Its kernel is Z(G_v) ⊇ Z(P), so it factors through
  Z(N)/Z(P), of order 4 (C2² or C4), with three nontrivial classes; one is w.
- No nontrivial class u is killed by two distinct v, v'. Otherwise u
  centralizes ⟨b_v, b_{v'}⟩I = B, so u ∈ C_C(B) ∩ Z(N) = I ∩ Z(N) = Z(P).
- The class of w is killed by no v: [w,b_v] = z_v ≠ 1, since b_v ∉ T and the
  kernel of b ↦ [b,w] is T.
- So the two remaining classes are each killed by at most one v (in the C4 case they are inverse and are killed by the same v).
  Hence some v0 has ψ_{v0} injective, i.e. Z(G_{v0}) = Z(P).
- By equal centre orders (G1 ≅ G2 ≅ G3), |Z(G_v)| = |Z(P)| for all v. ∎

**Lemma 3.4.** c0² ∉ Z(P)², and [Z(N)² : Z(P)²] = 2. Also
|Z(M)| = |Z(N)| = 4|Z(P)| with Z(P) < Z(M) ≤ I.

*Proof.*

- Ω1Z(N) = W ≤ D (leaf hypothesis), and c0 ∉ D since C0 = C∩D.
- If c0² = p² with p ∈ Z(P), then c0p^{-1} is an involution in Z(N)∖D.
  This is a contradiction.
- w is an involution, Z(N) = Z(P)⟨w, c0⟩ is abelian and [Z(N):Z(P)] = 4, so
  c0² ∈ Z(P)⟨w⟩. Write c0² = p·w^δ. Squares in Z(N) are
  (p'w^i c0^j)² = p'²c0^{2j}, so Z(N)² = Z(P)²⟨c0²⟩ with c0⁴ = p² ∈ Z(P)²
  and c0² ∉ Z(P)². Hence the index is 2.
- The last claim: M ≅ N, Z(P) ≤ I ≤ M is central, and Z(M) ≤ I by
  Lemma 1.1. ∎

*Remark.* Lemma 3.4 is a constraint, not a contradiction. Z(N), Z(P) and
Z(M) are different subgroups, so the descent rule does not apply to their
℧1-invariants. (In β the rule Y ↦ Z(Y)² gives Z(P)² on all G_v but a strictly
larger group on N.)

**Lemma 3.5 (f-image, proved part).** Let f : M → N be an isomorphism.
Then Z(N) = f(Z(M)) ≤ f(I). So f(I) is an abelian subgroup of N containing
Z(N), hence containing c0 ∉ D.

*Unverified working notes (NOT proved; do not use without proof).* A sketch
in this round suggested f(I) = (I∩f(I))·Z(N) with [I : I∩f(I)] = 4, and
symmetric statements for f^{-1}(I) (B = f^{-1}(I)·Z(M)). These are leads for
the next attack, not results.

*Unverified note.* With T(Y) := C_Y(A_Y/Z(Y)) as in L2, Lemma 3.3 suggests
T(G_v) = T(N)⟨b_v⟩. Not checked.

**What β still needs.** The candidate descent subgroups are Z(P) (common
centre of N and the G_v, but on M we have Z(M) ≠ Z(P)) and Z(N) (not normal
in G_v with the right weight). Neither closes. **β is OPEN.**

## 4. Sub-branch α: proved structure and the ε-subsplit

Assume α: Z(N) = Z(P)W. Then Z(N)/Z(P) has order 2.

**Lemma 4.1.** In α: |Z(M)| = |Z(N)| = 2|Z(P)| and Z(G_v) = Z(P) for all v.
The squares of all five centres equal Z(P)², and descent forces
Z(P) = R, Z(M) = U and Z(N) = W.

*Proof.* (This is the L2 lines 113–119 argument, valid verbatim here.)

- Z(N) = Z(P)W, so Z(N)² = Z(P)², because W is elementary abelian.
- |Z(M)| = |Z(N)| = 2|Z(P)| (M ≅ N), and Z(P) ≤ Z(M) ≤ I. U ≤ Z(M) and
  U ⊄ Z(P) (since [U:R] = 2), so Z(M) = Z(P)U and Z(M)² = Z(P)².
- Z(G_v) = C_{Z(N)}(b_v) (Lemma 1.1), and w does not commute with b_v
  (z_v ≠ 1). So Z(G_v) = Z(P) and Z(G_v)² = Z(P)².
- So the rule Y ↦ Z(Y)² gives the same subgroup Z(P)² in all five groups.
  By Descent (CONTEXT Lemma 10 / L2 Setup), minimality forces Z(P)² = 1.
  So Z(P) is elementary, Z(P) = R, Z(N) = W and Z(M) = U. ∎


**Definition.** Subsplit α by ε : N → F2:

- **α0:** ε ≡ 0, i.e. [C,N] ≤ I, equivalently N centralizes [B,C]
  (Lemma 2.1).
- **α1:** ε ≢ 0.

**Lemma 4.2 (α0).** If ε ≡ 0, then [B,C] ≤ R. Moreover
Z2(N) ∩ C = Z2(G_v) ∩ C = X2 := {c ∈ C : [c,N] ≤ R} for all v. So X2 is
given by a common rule in N, G_1, G_2 and G_3.

*Proof.*

- [B,C] is centralized by N (Lemma 2.1) and by B. So [B,C] ≤ Z(P) = R.
- Z(G_v) = R = Z(P) (Lemma 4.1 together with ψ_v injective). Then
  Z2(G_v) ∩ C = {c : [c,G_v] ≤ R} = {c : [c,N] ≤ R}, because [c,b_v] ∈ [B,C] ≤ R
  automatically. Likewise Z2(N) ∩ C, using Z(N) = W and
  [c,N] ≤ W ⟺ [c,N] ≤ R. The latter holds because [C,N] ≤ I and W ∩ I = R. ∎

**Why α0 does not close.** The same rule on M gives E := {b ∈ B : [b,M] ≤ U},
the subgroup of L3 §3. E ≠ X2, since w ∈ X2∖B. So the descent rule fails.
(It is plausible, but not checked, that |E| = |X2| via f.) **α0 is OPEN.**

**α1** (some x ∈ N has c^x ≡ cw mod I) has no new progress beyond the L4
normal form. **α1 is OPEN.**

## 5. Residual table (Lean-encodable hypotheses)

Every residual carries the leaf hypothesis `row` together with the L4
normal-form facts (L4 draft §§1–2) as hypotheses.

| Residual | Extra hypotheses | Status |
|---|---|---|
| `partialOne_aOne_alpha_eps0` | a = 1; Z(N) = Z(P)·Ω1Z(N); Z(P) elementary abelian; [C,N] ≤ B∩C | OPEN (Lemmas 2.1, 4.1, 4.2 proved) |
| `partialOne_aOne_alpha_eps1` | a = 1; Z(N) = Z(P)·Ω1Z(N); Z(P) elementary abelian; ¬([C,N] ≤ B∩C) | OPEN (Lemmas 2.1, 4.1 proved) |
| `partialOne_aOne_beta` | a = 1; (B∩C)·Z(N) = C | OPEN (Lemmas 3.1–3.4 and 3.5 (proved part) proved; Z(G_v) = Z(P) and [Z(N)²:Z(P)²] = 2) |
| `partialOne_aLarge` | a ≥ 2 | OPEN (L4 §5 facts only; optional subsplit n = 2 / n ≥ 4) |

Exhaustiveness:

- a = 1 ∨ a ≥ 2 is trivial.
- Within a = 1, α ∨ β holds by Lemma 1.1 ([Z(N):Z(P)] ∈ {2,4}).
- Within α, α0 ∨ α1 holds by excluded middle.
- In Lean: α is `Nat.card (Z N) = 2 * Nat.card (Z P)` and β is
  `Nat.card (Z N) = 4 * Nat.card (Z P)`. The proof of Lemma 1.1 provides the
  disjunction.

## 6. GAP screening

Script: `lean/L4b/leaf_O4_strictEven_partialOne_check.g`; output in
`leaf_O4_strictEven_partialOne_check.out`. It runs on all non-abelian groups
of order 32 and 64 (the order-128 sample was stopped at the time budget).

- **S1** (Lemma 2.1, generic pairing): pairs B ≠ C of abelian normal
  self-centralizing subgroups with [B,P] ≤ B∩C. For each class representative x,
  test [C,x] ≤ I ⟺ x ∈ C_P([B,C]).
- **S2** (Lemma 3.2, generic): N ⊴ P with P/N ≅ C2², B abelian normal
  self-centralizing, BN = P, [B,P] ≤ B∩N; test [B,Z(N)] ≤ Z(P).

Results (order 128 was stopped at the 10-minute budget; counts are
cumulative):

```
order 32 S1 tests 720 fails 0 S2 tests 868 fails 0
order 64 S1 tests 5706 fails 0 S2 tests 14600 fails 0
```

Both generic lemmas hold on every tested configuration, which is consistent
with their proofs.

## 7. Transfer notes

- Lemma 2.1 and Lemma 3.2 are generic and need no leaf hypotheses. They apply
  verbatim to `leaf_O4_strictEven_partialTwo` and the k ≥ 2 siblings, with
  H, J in place of B, C, whenever [H,P] ≤ H∩J.
- The α/β split by [Z(N):Z(P)] applies to every a = 1 branch where
  Z(N) ≤ C and Z(N)∩I = Z(P).

## 8. Suggested attacks

- **β:** combine c0² ∉ Z(P)² (Lemma 3.4) with Z(N) ≤ f(I) (Lemma 3.5).
  f(I) is abelian with f(Z(M)) = Z(N), and Z(M) ≤ I is (by symmetry) of the
  same shape. This suggests comparing ℧1 of I and f(I) to find a common
  characteristic subgroup of all five groups (candidate: ℧1(I)∩Z(P)).
- **α0:** E vs X2. Find a characteristic subgroup of M that equals X2 as a
  set (not merely f-image), e.g. via Z2(M) ∩ C_M(Z2(M)∩...).
- **aLarge:** Z(C_N(I)) = IW versus Z(C_M(I)) = I. Try a weight comparison of
  C_Y(I) across the five groups.



