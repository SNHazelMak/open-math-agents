# leaf_O4_strictMixed — L4 draft (cycle 3, j = 4 rows of strict weight)

## Status

**Partial.**

- **Row `a = e ∧ k = 4`**: Theorem A.
  - The sub-case y ∉ R is proved in full (§3.4).
  - The sub-case y ∈ R is proved except for one step, flagged **[RP1]** in §3.5,
    which needs review.
- **Rows with k ≥ 8 at a = e**: restricted by Proposition B (§5), which is a
  transfer of L3 §7. This is a sketch and needs review **[RP2]**.
- **Row a < e**: open. Notes are in §6.

## Sources

All of these are accepted unless stated otherwise.

- L2 `leaf_O4_draft.md` and its review (ACCEPT as split): setup, the
  strict-weight facts, and the lemma "D = FL ⇒ k ≥ 4".
- L3 `leaf_O4_strictEven_draft.md`: §2 and §3 are reviewed and independent of j.
  - §4 case (4,4), §6 and §7 were never reviewed for j = 4. They are re-derived
    below.
  - §9 is not imported.
- CONTEXT facts: the descent criterion F13 and the equal-order fact F10.

Nothing on the do-not-cite lists is used.

## 1. Setup and notation (CASETREE §1)

Subgroups:

- H = H_M, J = H_N, B = K_M = Z(H), C = K_N = Z(J).
- F = H∩D, L = J∩D, X = H∩J.
- I = B∩C, T = B∩D, C₀ = C∩D, T₀ = B∩J, C₁ = C∩H.

Indices:

- e = [M:H] = [D:F] = [D:L].
- a = [F:X] = [L:X].
- j = 4 = [B:T].
- n = e/a = [D:FL] = [P:HJ].
- k = [T₀:I] = [C₁:I] = [H:XB] = [J:XC] (`O4.k`).
- [L:XC₀] = k/2.

Standing facts (L2 and L3 §2):

- All of the subgroups above are P-normal.
- C_P(B) = H.
- X ≤ H centralizes B.
- [B,C] ≤ I.
- [B,J] ≤ T₀.
- Fixed-index bound: every g ∈ M∖H satisfies [B : C_B(g)] ≥ 4.

For j = 4:

- U ≤ T₀ and U ∩ I = R.
- J_e := J ∩ M = LC, and [J:J_e] = 2.

For a > 1:

- Z(M) = U, Z(N) = W and Z(P) = R (L3 §2 (3)).
- U is elementary (CONTEXT).
- [M:D] = [N:D] = 2 is not used.

The relevant fact here is [B:T] = 4 = [M:D]. Hence H = FB and M = DB. To see
this, note B ∩ F = T, so [FB:F] = 4 = [H:F].

**§3 of L3 (reviewed).** Let E := {b ∈ B : [b,M] ≤ U}. Then E does not project
onto V, the 2-dimensional space of directions. In other words, the lines are
G_v = N⟨b⟩ for b ∈ B lying over v ∈ V∖0.

B is written additively, and g ∈ P acts by g − 1.

**Product formula.** Let A ⊴ Y and T ⊴ Y with T abelian and Y = AT. Then

  Φ(Y) = Φ(A) · T² · [A,T].

Proof: Y′ = A′[A,T] because T′ = 1, and (at)² ≡ a²t² mod [A,T]. Moreover
A ≤ Y ⇒ Φ(A) ≤ Φ(Y).

## 2. Exhaustive residual split

k is a power of 2. At a = e we have D = FL, so k ≥ 4 by L2. At a < e we have
k ≥ 2.

| row | condition | status |
|---|---|---|
| `fullFour`  | a = e ∧ k = 4  | Thm A (y∉R proved; y∈R modulo [RP1]) |
| `fullEight` | a = e ∧ k = 8  | OPEN; restricted by Prop B (2),(3) |
| `fullLarge` | a = e ∧ 16 ≤ k | OPEN; T₀/U noncyclic (Prop B (1)) |
| `partial`   | a < e          | OPEN |

Lean encoding:

- Case-split on `a = e`.
- In the `a = e` branch, `4 ≤ k` is part of `strictMixed`, and k is a power of 2,
  so `k = 4 ∨ k = 8 ∨ 16 ≤ k`.
- `strictMixed` also supplies `I = R` and `centerD = U ⊔ W` in the `a = e` branch.

If wanted, `fullFour` can be split further into `y ∈ R` and `y ∉ R`. Here
y := [p,ℓ] as defined in §3.2.

## 3. Theorem A: a = e and k = 4 ⇒ common descent

Since a = e:

- D = FL, so M = HL and N = FJ.
- I = R is central in P.
- [T₀:U] = 2. Indeed U ∩ I = R = I and [U:R] = 2 (CONTEXT), so
  [T₀:U] = [T₀:I]/[U:I] = k/2 = 2.
- [L:XC₀] = 2.

### 3.1 The pairing

Since I = R is central and [B,C] ≤ R, the map (b,c) ↦ [b,c] is biadditive. Hence
[2b,c] = 2[b,c] = 0 (R is elementary), so 2B ≤ C_B(C).

C_B(C) ≤ C_P(C) ∩ B = J ∩ B = T₀, using C_P(C) = J by J-optimality.
So **2B ≤ T₀**.

### 3.2 The characters ρ = μ ≠ 0

Fix ℓ ∈ L∖XC₀ with β := ℓ − 1, and fix p ∈ T₀∖U.

- Since [T₀:U] = 2, every element of P acts trivially on T₀/U. Hence βp ∈ U.
- Put **y := βp**.
- **y ≠ 0.** Otherwise ℓ centralizes p. H centralizes p because p ∈ B = Z(H).
  So p ∈ Z(HL) = Z(M) = U, a contradiction.
- βU = 0, since U = Z(M) and ℓ ∈ M.

By 2B ≤ T₀ and [B,L] ≤ [B,J] ≤ T₀, there are characters ρ, μ : B → F₂ with

  2b ≡ ρ(b)p and βb ≡ μ(b)p (mod U).

Then

  (ℓ² − 1)b = 2βb + β²b = β(2b) + β(βb) = ρ(b)y + μ(b)y.

**ℓ² ∈ X.**

- ℓ² ∈ L ≤ M, and ℓ² ∈ XC₀ because [L:XC₀] = 2.
- The map b ↦ (ℓ²−1)b is a homomorphism with image ≤ ⟨y⟩, so
  [B : C_B(ℓ²)] ≤ 2.
- By the fixed-index bound, ℓ² ∈ H. Hence ℓ² ∈ H ∩ J = X.

So (ℓ²−1)B = 0. Since y ≠ 0, this gives **ρ = μ**.

**μ ≠ 0.** If μ = 0, then [B,L] ≤ U and [B,H] = 1, so [B,M] ≤ U, i.e. E = B.
This contradicts L3 §3.

Fix b₁ with μ(b₁) = 1. Then 2b₁ = p + u and βb₁ = p + u′ with u, u′ ∈ U. So

  y = βp = β(2b₁ − u) = 2βb₁ = 2p + 2u′ = 2p,

using that U is elementary. Therefore:

- **(5a)** T₀² = 2T₀ = ⟨2p⟩ + 2U = ⟨y⟩.
- **(5b)** [T₀,M] = [T₀,L] = ⟨y⟩.
- **(5c)** Φ(M) ≤ Φ(D)T₀. Indeed M = DB with B abelian and normal, so
  Φ(M) = Φ(D)·2B·[D,B]. Here 2B ≤ T₀, and [D,B] = [L,B] ≤ ⟨p⟩ + U = T₀.
- **(6)** Φ(Φ(M)) ≤ Φ(Φ(D))·⟨y⟩. This follows from the product formula:
  Φ(Φ(D)T₀) = Φ(Φ(D))·T₀²·[Φ(D),T₀], with [Φ(D),T₀] ≤ [D,T₀] = [L,T₀] = ⟨y⟩.
- Also b₁² ∈ Φ(M) and b₁⁴ = 2(p+u) = y ≠ 0. Hence 1 ≠ ⟨y⟩ ≤ Φ(Φ(M)).

**Directions (the "note in §3.2").** The image of the hyperplane ker μ in
V = B/T is either all of V or a line. In either case:

- some v₀ ≠ 0 has a lift b₀ ∈ ker μ;
- some v has a lift b₁ with μ(b₁) = 1, because otherwise ker μ ⊇ B∖T, and B∖T
  generates B (|V| = 4), so μ = 0.

Nothing more about T ∩ ker μ is needed.

### 3.3 Odd elements of J (L3 §6, re-derived)

Fix t ∈ J∖J_e with α := t − 1. Then P = M⟨t⟩.

- **αU ≤ R.** t² ∈ M acts trivially on U, and U is elementary. So on U,
  α² = (t²−1) − 2α = 0. Hence αU ≤ C_U(t) = C_U(M⟨t⟩) = U ∩ Z(P) = R.
- **δ := αp ∈ U.** This holds because [T₀:U] = 2.
- Let ν : B → F₂ be given by αb ≡ ν(b)p (mod U), using [B,J] ≤ T₀.

**t² ∈ XC.** We have t² ∈ J_e = LC = ⟨ℓ⟩XC₀C = ⟨ℓ⟩XC. Write t² = ℓ^η·x·c.

- On B, (t²−1) = 2α + α², and both terms map B into U:
  - α(2b) = ρ(b)δ + αu ∈ U;
  - α(αb) = ν(b)δ + αu′ ∈ U.
- On the other hand, (ℓ^η x c − 1)b ≡ ημ(b)p (mod U). This uses that x
  centralizes B, that [b,c] ∈ R ≤ U, and that ℓ fixes p mod U.
- Since μ ≠ 0, this forces **η = 0**.

**δ ∈ R.**

- αδ = α²p = (t²−1)p − 2αp = (xc − 1)p − 2δ.
- The first term is 0: p ∈ T₀ ≤ J, so c ∈ C = Z(J) fixes p, and x ∈ H fixes p.
- The second term is 0 because δ ∈ U and U is elementary.
- So t fixes δ ∈ U = Z(M), hence δ ∈ Z(P) = R.

**Commutator relation.**

- [ℓ,t] ∈ [L,P] ≤ XC₀, because L/XC₀ has order 2 and both are P-normal.
- Elements of XC₀ act on B with differences in R.
- Hence the commutator of operators αβ − βα maps B into R.
- Now αβb = μ(b)δ + αu ∈ R, and βαb = ν(b)y + βu″ = ν(b)y.
- Therefore **ν(b)·y ∈ R for every b**.

### 3.4 Case y ∉ R (fully proved)

**ν = 0.** By §3.3, ν(b)y ∈ R for all b, and y ∉ R. So αB ≤ U.

Take b₀ ∈ ker μ lying over some v₀ ≠ 0. The note in §3.2 shows such b₀ exists.

**[b₀,N] ≤ U.** We have N = FJ and J = J_e⟨t⟩ = ⟨ℓ⟩XC⟨t⟩.

- F ≤ H and X centralize b₀.
- [b₀,C] ≤ R.
- [b₀,ℓ] ∈ μ(b₀)p + U = U.
- [b₀,t] ∈ αB ≤ U.
- U is N-invariant, so this extends to all of N.

Also 2b₀ ≡ ρ(b₀)p = 0 (mod U), so b₀² ∈ U.

Now apply the product formula to G_{v₀} = N·(⟨b₀⟩U). Here ⟨b₀⟩U ≤ B is abelian
and is normal in G_{v₀}. So

  Φ(G_{v₀}) = Φ(N)·⟨b₀²⟩·2U·[N,⟨b₀⟩U] ≤ Φ(N)U.

Next, Φ(Φ(N)U) = Φ(Φ(N))·2U·[Φ(N),U] = Φ(Φ(N)). This uses Φ(N) ≤ D ≤ M, so
[Φ(N),U] = 1. Hence

  Φ(Φ(G_{v₀})) = Φ(Φ(N)),

with "≥" because N ≤ G_{v₀}.

By F10 (equal orders of verbal subgroups across the lines), |Φ(Φ(G_v))| is
independent of v. Together with Φ(Φ(N)) ≤ Φ(Φ(G_v)), this gives
Φ(Φ(G_v)) = Φ(Φ(N)) for every v.

Choose v with a lift b₁, μ(b₁) = 1. Then b₁² ∈ Φ(G_v) and b₁⁴ = y. Hence
**y ∈ Φ(Φ(N))**.

By (6), Φ(Φ(M)) ≤ Φ(Φ(D))⟨y⟩ ≤ Φ(Φ(N)), and Φ(Φ(N)) ∋ y ≠ 1. So Φ∘Φ is a
nontrivial common descent (F13): the minimal counterexample is excluded. ∎(y∉R)

### 3.5 Case y ∈ R

Here:

(7) [B,N] ≤ T₀, [T₀,N] ≤ R, T₀² = ⟨y⟩ ≤ R.

Justification: T₀ = ⟨p⟩ + U.

- βp = y and αp = δ ∈ R.
- C fixes T₀ ≤ J.
- βU = 0 and αU ≤ R.

Let Q(Y) := [Φ(Y),Y]·Φ(Φ(Y)). Q is verbal.

**[RP1] Claim: R ∩ Q(N) contains y.**

Sketch:

1. Φ(N) acts on B through t² ≡ c (mod X), with [B,Φ(N)] ≤ R.
2. On a line G_v with b over v, [b, Φ(N)] contributes to [Φ(G_v), G_v].
3. Comparing the v₀-line (μ = 0) with a μ = 1 line, F10 forces y ∈ Q(N).

Step 3 was checked in session but is **not written in full here**; a reviewer
should treat it as unverified.

Given [RP1], the conclusion is as follows.

- [B, Φ(N)] ≤ R ∩ ⟨y⟩-type terms lie in Q(N), so Q(G_v) = Q(N) for every v.
- By (5c) and the product formula, Q(M) ≤ Q(D)⟨y⟩ ≤ Q(N).
- So Q is a nontrivial common descent (F13). ∎(y∈R, modulo [RP1])

## 4. GAP checks

Script: `leaf_O4_strictMixed_check.g`. It tests the γ₄-adjoining lemma used in
Prop B (2):

> G = N⟨b⟩, [G:N] = 2, b in an abelian normal subgroup A of G, and
> [[[⟨b⟩,N],N],N] = 1 ⇒ γ₄(G) = γ₄(N).

The run covered all non-abelian groups of order 32 and 64, and order-128 ids
≡ 0 mod 7, using up to 2 choices of b per (N, A).

- Order 32: tests = 6572, hits = 6560, **fails = 0**.
- Order 64: tests = 121344, hits = 121120, **fails = 0**.
- Order 128: not completed. The run hit the 540 s time cap (exit 124).

The product formula and the operator computations of §3 are elementary identities
and were not separately machine-tested.

## 5. Proposition B (a = e, k ≥ 8) — transfer of L3 §7 [RP2]

In this setting [T₀:U] = k/2 ≥ 4 and P = HJ.

1. **T₀/U is not cyclic.** Sketch, as in L3 §7:
   - If T₀/U is cyclic, then L acts on T₀/U through a 2-group of automorphisms of
     a cyclic group.
   - Either the socle element 2^{m−1}r lifts into C_{T₀}(L) = C_{T₀}(M) = U, which
     is absurd.
   - Or some g ∈ L∖XC₀ acts trivially on T₀/U. The §3.2 computation with g in
     place of ℓ then makes 2b ∈ U for lifts in every direction, so E projects onto
     V, contradicting L3 §3.
2. **k = 8 ⇒ L acts trivially on T₀/U ≅ C₂².**
   - Suppose L acts nontrivially. Then L/XC₀ is cyclic of order 4, μ ≠ 0, and
     γ₄(M) ≠ 1.
   - Some b ∈ ker μ ∖ T exists, and it satisfies [b,N,N,N] = 1.
   - The γ₄-adjoining lemma (GAP-tested, §4) gives γ₄(G_v) = γ₄(N) = γ₄(P) ⊇ γ₄(M)
     on that line.
   - With F10 this yields a common descent γ₄.
3. **Consequence at k = 8.** A := L/XC₀ ≅ C₂² embeds into Hom(T₀/U, U) via
   ℓ ↦ (ℓ − 1).
   - This mirrors the hypothesis of strictEven §10, which is the template for
     closing `fullEight`.
   - It was not adapted here for lack of time.

## 6. Row `partial` (a < e, n ≥ 2) — notes only

- If k = 2:
  - L = XC₀, J_e = XC and J = XC⟨t⟩.
  - L centralizes C, and L acts on B with differences in I.
  - For g, h ∈ J_e, (g−1)(h−1) = 0 on B.
- I need not be central, since P ≠ HJ. So §3.1 (2B ≤ T₀) fails as stated. This is
  the main obstruction to transferring Theorem A.
- Comparing H′ = X′[X,h] with J′ = X′[X,t] gave nothing.

## 7. Transfer to sibling leaves

- Theorem A is the j = 4 mirror of strictEven `fullTwo`.
- The mechanism is:
  - (i) [T₀:U] = 2 gives the characters ρ = μ ≠ 0;
  - (ii) the fixed-index bound gives ℓ² ∈ X;
  - (iii) the descent functor Φ∘Φ when y ∉ R, and Q when y ∈ R.
- The mechanism applies to any sibling row with I = R central, P = HJ, and
  [T₀:U] = 2.
- Prop B transfers to any row with D = FL.
- L3 §8 uses j = 2 essentially and does not transfer.
