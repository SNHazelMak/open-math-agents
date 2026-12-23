import Mathlib

/-!
# Cluster A sub-sketch (s29Ao): `rank_mono` (L04) and `rank_strict_of_abelian_factor` (L06)

Informal source: `aletheia/g23/L2p4_gen.md` §1–§5, `aletheia/g24/Lp5b_gen.md` §1.
Notation: `S = Z(P)[p] = zTors p ⊤`, `N = ⟨M^P⟩`, `I_M = innerOf M`, `a = a(P) = eaRank p P`.

Proof shape (all glue below is proved):
* `rank_mono`: pick a maximum `M`; `block` gives an elementary abelian `D ≤ Aut P` centralising
  `I_M` with `|S|·|D ∩ I_M| ≤ |D|`; then `I_M D` is elementary abelian (proved) of order
  `|I_M||D|/|D ∩ I_M| ≥ |I_M||S| = |M| = p^a` (proved product formula + `card_inner`).
  `block` is a proved three-way case split: `M ≤ Z(P)` (central shifts), `M ⊴ P` non-central
  (`e = 1`, inequality (4)), `M` not normal (`e = 0`, inequality (3)).  The elementary-abelianness
  of cocycle-automorphism groups and their centralising of `I_M` are proved (`lshift_elemAb`,
  `centralizes_inner`).
* `rank_strict_of_abelian_factor` (L2p4 §5): pass to `P ≅ H₀ × B₀` with `B₀` a maximal abelian
  factor, so `S_{H₀} ≤ Φ(H₀)`; `rank_mono_strong` (proved from the leaves of `rank_mono` plus
  `char_shifts`, `inner_frat`) realises `a(H₀)` by automorphisms trivial on `H₀/Φ(H₀)`; extend by
  the identity on `B₀` (proved), adjoin the shifts `H₀ → B₀[p]` (`hom_shifts`), prove they commute
  and meet trivially, and conclude `a(Aut P) ≥ a(H₀) + 2a(B₀) > a(H₀) + a(B₀) ≥ a(P)`.

Sub-leaves (sorried):
| name | informal statement | source | difficulty |
|---|---|---|---|
| `card_inner` | for a maximum `M`: `|I_M|·|Z(P)[p]| = |M|` (kernel of conj on `M` is `S`, `S ≤ M`) | L2p4 §3 "dim I_M = a−r" | easy |
| `central_shifts` | nonabelian `P`: the shifts `x ↦ x s^{χ(x)}` (`χ` kills `Z(P)`, `s ∈ S`) give an elementary abelian subgroup of `Aut P` of order `|S|` with displacements in `S` | L2p4 §3 first paragraph | easy |
| `exists_inv_char` | `L < N` normal in a `p`-group `P` ⇒ a nonzero `P`-invariant `N → F_p` killing `L` exists | L2p4 §3 (fixed vector of a `p`-group on a nonzero `F_p`-space) | easy |
| `cocycles_normal` | `M ⊴ P` maximum, `λ` invariant nonzero on `M` killing `S`: the `λ`-shift cocycle automorphisms (values in `L = ker λ`) number at least `|M|` | L2p4 §1–§3, (2), (4), (5), (6) with `e = 1` | hard |
| `cocycles_nonnormal` | `M` maximum, `N ≠ M`, `λ` invariant nonzero on `N` killing `L = Z(N)[p]`: the `λ`-shift cocycle automorphisms number at least `|L|` | L2p4 §1–§3, (2), (3), (5), (6) with `e = 0` | hard |
| `inner_meet_nonnormal` | in that situation `|S|·|D ∩ I_M| ≤ |Z(N)[p]|` for any group `D` of `λ`-shifts | L2p4 §3 "intersection has dimension ℓ+e−r" | medium |
| `char_shifts` | `S ≤ Φ(P)`, `M ⊄ Φ(P)`: shifts along a character nonzero on `M` give order `|S|`, displacements in `S`, only `1` fixes `M` pointwise | L2p4 §5 (case `M ⊄ Φ(H)`) | easy |
| `inner_frat` | `[m, x] ∈ Φ(P)` for a finite `p`-group (Burnside: `P' ≤ Φ(P)`) | classical (Burnside basis theorem) | easy |
| `abelian_factor_frat` | `P ≅ H × B` (`B ≠ 1` abelian) ⇒ `P ≅ H₀ × B₀` with `B₀ ≠ 1` abelian, `H₀` nonabelian, `Z(H₀)[p] ≤ Φ(H₀)` (take `B₀` maximal; else `split_central` enlarges it) | L2p4 §5 first paragraph | medium |
| `eaRank_prod_le` | `a(H × B) ≤ a(H) + a(B)` (project to `H`, kernel inside `B`) | L2p4 §5 "ranks add on direct products" | medium |
| `hom_shifts` | `H` nonabelian `p`-group, `B` abelian: shifts `(h,b) ↦ (h, b φ(h))`, `φ ∈ Hom(H, B[p])`, form an elementary abelian group of order `≥ p^{2 a(B)}` (as `d(H) ≥ 2`), each `φ` killing `Φ(H)` | L2p4 §5 "shifts from H to A[p]" | medium |
-/

-- BEGIN DEFS
namespace OMA.S_mo_27861

/-- The automorphism tower of `G` (verbatim from `statements/mo-27861.lean`). -/
def tower (G : Type) [Group G] : ℕ → Σ H : Type, Group H
  | 0 => ⟨G, inferInstance⟩
  | (n + 1) =>
    letI := (tower G n).2
    ⟨MulAut (tower G n).1, inferInstance⟩

end OMA.S_mo_27861

namespace MO27861Skel

open OMA.S_mo_27861

/-- `G` is finite, `Aut G ≇ G`, and `Aut⁽ⁿ⁾ G ≅ G` for some `n ≥ 2` (exactly the body of `main`). -/
def OnCycle (G : Type) [Group G] : Prop :=
  Finite G ∧ IsEmpty (MulAut G ≃* G) ∧
    ∃ n : ℕ, 2 ≤ n ∧
      letI := (tower G n).2
      Nonempty ((tower G n).1 ≃* G)

/-- A complete group: trivial centre and every automorphism inner. -/
def IsCompleteGroup (K : Type) [Group K] : Prop :=
  Subgroup.center K = ⊥ ∧ Function.Surjective (MulAut.conj : K →* MulAut K)

/-- `G ≅ K × N` with `K` complete and `N` nilpotent (an "all-direct" member, S1/D1). -/
def DirectShape (G K N : Type) [Group G] [Group K] [Group N] : Prop :=
  Nonempty (G ≃* K × N) ∧ IsCompleteGroup K ∧ Group.IsNilpotent N

-- END DEFS

namespace PG

-- BEGIN PGDEFS
/-! ## Invariants (Lp5b, "Claim" and §0–§2 notation)

All invariants are honest definitions for an arbitrary group `P` and a prime `p`;
they are only *used* for finite `p`-groups. -/

open Subgroup

/-- `H` is elementary abelian of exponent dividing `p`. -/
def IsElemAb (p : ℕ) {P : Type} [Group P] (H : Subgroup P) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧ ∀ x ∈ H, x ^ p = 1

/-- `a(P)`: the largest dimension of an elementary abelian `p`-subgroup (Lp5b, Claim). -/
noncomputable def eaRank (p : ℕ) (P : Type) [Group P] : ℕ :=
  sSup {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}

/-- A *maximum*: an elementary abelian subgroup of dimension `a(P)`. -/
def IsMaximum (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : Prop :=
  IsElemAb p M ∧ Nat.card M = p ^ eaRank p P

/-- The cost of `M`: `log_p |(⟨M^P⟩)'|`. -/
noncomputable def maxCost (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : ℕ :=
  Nat.log p (Nat.card ↥⁅normalClosure (M : Set P), normalClosure (M : Set P)⁆)

/-- `q(P) = min` of the cost over all maxima (Lp5b, Claim). -/
noncomputable def qInv (p : ℕ) (P : Type) [Group P] : ℕ :=
  sInf {c : ℕ | ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = c}

/-- Exponent of the centre (P3 §1). -/
noncomputable def zExp (P : Type) [Group P] : ℕ := Monoid.exponent (center P)

/-- `|S|` for `S = Z(P)[p]`; thus `r = log_p (sCard p P)` and `r ≥ 2 ↔ p < sCard p P`. -/
noncomputable def sCard (p : ℕ) (P : Type) [Group P] : ℕ :=
  Nat.card {z : P // z ∈ center P ∧ z ^ p = 1}

/-- The centre is elementary abelian (`S = Z(P)`, Lp5b §5 end / §6). -/
def ZElem (p : ℕ) (P : Type) [Group P] : Prop := ∀ z ∈ center P, z ^ p = 1

/-- `S = Z(P)[p] ≤ Φ(P)` (Lp5b §1). -/
def SLeFrat (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ z ∈ center P, z ^ p = 1 → z ∈ frattini P

/-- A normal maximum. -/
def IsNormalMax (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : Prop :=
  IsMaximum p M ∧ M.Normal

/-- The large-centralizer alternative of Lp5b §4–§5: a normal maximum `M` with `C_P(M) > M`. -/
def BigCent (p : ℕ) (P : Type) [Group P] : Prop :=
  ∃ M : Subgroup P, IsNormalMax p M ∧ M < centralizer (M : Set P)

/-- Lp5b §5 conclusion "T is the unique subgroup of order p in W = P/M", phrased without
quotients: for every normal maximum `M` with `C_P(M) > M` there is exactly one subgroup `H ≥ M`
with `|H : M| = p`. -/
def UniqAbove (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ M : Subgroup P, IsNormalMax p M → M < centralizer (M : Set P) →
    ∃! H : Subgroup P, M ≤ H ∧ Nat.card H = p * Nat.card M

/-- A nonabelian *equality edge* `P → Aut P` of `p`-groups (Lp5b §1): `P`, `Aut P` are `p`-groups,
`P` is nonabelian and `a(Aut P) = a(P)`. -/
def Edge (p : ℕ) (P : Type) [Group P] : Prop :=
  IsPGroup p P ∧ IsPGroup p (MulAut P) ∧ ¬ IsMulCommutative P ∧ eaRank p (MulAut P) = eaRank p P

-- END PGDEFS

/-! ## Cluster A: rank monotonicity (L2p4 §1–§5) -/

section ClusterA
variable {p : ℕ} {P : Type} [Group P]

/-! ### Definitions -/

/-- `Z(N)[p]`, the `p`-torsion of the centre of `N`, as a subgroup of `P`. -/
def zTors (p : ℕ) (N : Subgroup P) : Subgroup P where
  carrier := {x | x ∈ N ∧ x ∈ centralizer (N : Set P) ∧ x ^ p = 1}
  one_mem' := ⟨N.one_mem, (centralizer _).one_mem, one_pow _⟩
  mul_mem' := by
    rintro x y ⟨hxN, hxC, hxp⟩ ⟨hyN, hyC, hyp⟩
    refine ⟨N.mul_mem hxN hyN, (centralizer _).mul_mem hxC hyC, ?_⟩
    have hc : Commute x y := mem_centralizer_iff.mp hyC x hxN
    rw [hc.mul_pow, hxp, hyp, one_mul]
  inv_mem' := by
    rintro x ⟨hxN, hxC, hxp⟩
    exact ⟨N.inv_mem hxN, (centralizer _).inv_mem hxC, by rw [inv_pow, hxp, inv_one]⟩

/-- `I_M`: the inner automorphisms induced by `M`. -/
def innerOf (M : Subgroup P) : Subgroup (MulAut P) := M.map (MulAut.conj : P →* MulAut P)

/-- `α` is a cocycle automorphism `g ↦ c(g) g` with `c : P → L` vanishing on `L`. -/
def IsLShift (L : Subgroup P) (α : MulAut P) : Prop :=
  (∀ g : P, α g * g⁻¹ ∈ L) ∧ ∀ l ∈ L, α l = l

/-- `λ : N → F_p` is a nonzero `P`-invariant character killing `L`. -/
def IsInvChar (L : Subgroup P) {N : Subgroup P} (lam : N →* Multiplicative (ZMod p)) : Prop :=
  lam ≠ 1 ∧ (∀ x : N, (x : P) ∈ L → lam x = 1) ∧
    ∀ (g : P) (x y : N), (y : P) = g * x * g⁻¹ → lam y = lam x

/-- `α` is an `L`-cocycle automorphism whose restriction to `N` is `λ·s` for some `s ∈ S`
(the automorphisms `D_c` of L2p4 §3). -/
def IsLamShift (L : Subgroup P) {N : Subgroup P} (lam : N →* Multiplicative (ZMod p))
    (α : MulAut P) : Prop :=
  IsLShift L α ∧ ∃ s ∈ center P, s ^ p = 1 ∧
    ∀ n : N, α n * (n : P)⁻¹ = s ^ (Multiplicative.toAdd (lam n)).val

/-- Every element of `D` acts trivially on `P/Φ(P)`. -/
def FratTriv (D : Subgroup (MulAut P)) : Prop := ∀ α ∈ D, ∀ x : P, α x * x⁻¹ ∈ frattini P

/-! ### Sub-leaves -/

/-- **[A1] L2p4 §3.** For a maximum elementary abelian `M`, `|I_M| · |Z(P)[p]| = |M|`
(`S ≤ M` by maximality and `ker(conj|_M) = M ∩ Z(P) = S`). Difficulty: easy. -/
theorem card_inner [Finite P] (hp : p.Prime) {M : Subgroup P} (hM : IsMaximum p M) :
    Nat.card (innerOf M) * sCard p P = Nat.card M := by
  sorry

/-- **[A2] L2p4 §3, first paragraph (central shifts).** For a finite nonabelian `p`-group, a
nonzero `χ : P → F_p` killing `Z(P)` and the shifts `x ↦ x s^{χ(x)}`, `s ∈ Z(P)[p]`, give an
elementary abelian subgroup of `Aut P` of order `|Z(P)[p]|` with displacements in `Z(P)[p]`.
Difficulty: easy. -/
theorem central_shifts [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) :
    ∃ D : Subgroup (MulAut P), IsElemAb p D ∧ sCard p P ≤ Nat.card D ∧
      ∀ α ∈ D, ∀ g : P, α g * g⁻¹ ∈ zTors p (⊤ : Subgroup P) := by
  sorry

/-- **[A3] L2p4 §3 (invariant characters).** If `L < N` are normal subgroups of a finite
`p`-group `P`, there is a nonzero `P`-invariant homomorphism `N → F_p` killing `L` (a `p`-group
fixes a nonzero vector of the nonzero `F_p`-space `Hom(N/L, F_p)`). Difficulty: easy. -/
theorem exists_inv_char [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {N L : Subgroup P}
    (hN : N.Normal) (hL : L.Normal) (hLN : L < N) :
    ∃ lam : N →* Multiplicative (ZMod p), IsInvChar L lam := by
  sorry

/-- **[A4] L2p4 §1–§3, case `N = M` (`e = 1`).** Let `M ⊴ P` be a maximum elementary abelian
subgroup and `λ : M → F_p` a nonzero `P`-invariant character killing `Z(P)[p]`; put
`L = ker λ`. The automorphisms `g ↦ c(g) g` given by cocycles `c : P → L` with `c|_M = λ s`
(`s ∈ S`) number at least `|M|`: their dimension is `ℓ − r + h + r − rank U` and
`rank U ≤ h − 1` by (4). Difficulty: hard. -/
theorem cocycles_normal [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {M : Subgroup P}
    (hM : IsMaximum p M) (hMn : M.Normal) (lam : M →* Multiplicative (ZMod p))
    (hl : IsInvChar (zTors p (⊤ : Subgroup P)) lam) :
    ∃ D : Subgroup (MulAut P), (∀ α ∈ D, IsLamShift (lam.ker.map M.subtype) lam α) ∧
      Nat.card M ≤ Nat.card D := by
  sorry

/-- **[A5] L2p4 §1–§3, case `N ≠ M` (`e = 0`).** Let `M` be a maximum elementary abelian
subgroup with normal closure `N ≠ M`, `L = Z(N)[p]` and `λ : N → F_p` a nonzero `P`-invariant
character killing `L`. The automorphisms `g ↦ c(g) g` given by cocycles `c : P → L` with
`c|_N = λ s` (`s ∈ S`) number at least `|L|`: their dimension is `ℓ − r + h + r − rank U` and
`rank U ≤ h` by (3). Difficulty: hard. -/
theorem cocycles_nonnormal [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {M : Subgroup P}
    (hM : IsMaximum p M) (hMn : normalClosure (M : Set P) ≠ M)
    (lam : normalClosure (M : Set P) →* Multiplicative (ZMod p))
    (hl : IsInvChar (zTors p (normalClosure (M : Set P))) lam) :
    ∃ D : Subgroup (MulAut P),
      (∀ α ∈ D, IsLamShift (zTors p (normalClosure (M : Set P))) lam α) ∧
      Nat.card (zTors p (normalClosure (M : Set P))) ≤ Nat.card D := by
  sorry

/-- **[A6] L2p4 §3 (intersection with `I_M`, case `N ≠ M`).** In the situation of [A5], an inner
automorphism by `m ∈ M` which is a `λ`-shift fixes `M`, hence (as `λ|_M ≠ 0`) has `s = 1`, hence
`m ∈ Z(N)[p]`; so `|S| · |D ∩ I_M| ≤ |Z(N)[p]|` for every group `D` of `λ`-shifts.
Difficulty: medium. -/
theorem inner_meet_nonnormal [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {M : Subgroup P}
    (hM : IsMaximum p M) (lam : normalClosure (M : Set P) →* Multiplicative (ZMod p))
    (hl : IsInvChar (zTors p (normalClosure (M : Set P))) lam) (D : Subgroup (MulAut P))
    (hD : ∀ α ∈ D, IsLamShift (zTors p (normalClosure (M : Set P))) lam α) :
    sCard p P * Nat.card (D ⊓ innerOf M : Subgroup (MulAut P)) ≤
      Nat.card (zTors p (normalClosure (M : Set P))) := by
  sorry

/-- **[A7] L2p4 §5 (case `M ⊄ Φ`).** If `Z(P)[p] ≤ Φ(P)` and `M ⊄ Φ(P)`, a character
`χ : P → F_p` nonzero on `M` gives shifts `x ↦ x s^{χ(x)}` (`s ∈ Z(P)[p]`): an elementary abelian
subgroup of `Aut P` of order `|Z(P)[p]|`, displacements in `Z(P)[p]`, and only the identity among
them fixes `M` pointwise. Difficulty: easy. -/
theorem char_shifts [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hS : SLeFrat p P)
    {M : Subgroup P} (hMf : ¬ M ≤ frattini P) :
    ∃ D : Subgroup (MulAut P), IsElemAb p D ∧ sCard p P ≤ Nat.card D ∧
      (∀ α ∈ D, ∀ g : P, α g * g⁻¹ ∈ zTors p (⊤ : Subgroup P)) ∧
      ∀ α ∈ D, (∀ m ∈ M, α m = m) → α = 1 := by
  sorry

/-- **[A8] Burnside.** In a finite `p`-group commutators lie in the Frattini subgroup.
Difficulty: easy (classical). -/
theorem inner_frat [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (m x : P) :
    m * x * m⁻¹ * x⁻¹ ∈ frattini P := by
  sorry

/-- **[A9] L2p4 §5, first paragraph.** A finite nonabelian `p`-group with a nontrivial abelian
direct factor is `H₀ × B₀` with `B₀ ≠ 1` abelian, `H₀` nonabelian and `Z(H₀)[p] ≤ Φ(H₀)`
(choose `B₀` of maximal order; a central element of order `p` outside `Φ(H₀)` would split off a
further `C_p`). Difficulty: medium. -/
theorem abelian_factor_frat [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) {H B : Type} [Group H] [Group B] [Finite H] [Finite B]
    [Nontrivial B] (e : P ≃* H × B) (hB : ∀ x y : B, x * y = y * x) :
    ∃ (H₀ B₀ : Type) (_ : Group H₀) (_ : Group B₀) (_ : Finite H₀) (_ : Finite B₀),
      Nonempty (P ≃* H₀ × B₀) ∧ Nontrivial B₀ ∧ (∀ x y : B₀, x * y = y * x) ∧
      ¬ IsMulCommutative H₀ ∧ SLeFrat p H₀ := by
  sorry

/-- **[A10] L2p4 §5 (ranks on direct products, `≤` half).** `a(H × B) ≤ a(H) + a(B)`.
Difficulty: medium. -/
theorem eaRank_prod_le {H B : Type} [Group H] [Group B] [Finite H] [Finite B] (hp : p.Prime) :
    eaRank p (H × B) ≤ eaRank p H + eaRank p B := by
  sorry

/-- **[A11] L2p4 §5 (shifts into the abelian factor).** For a finite nonabelian `p`-group `H`
(so `d(H) ≥ 2`) and a finite abelian `B`, the automorphisms `(h, b) ↦ (h, b φ(h))` with
`φ ∈ Hom(H, B[p])` form an elementary abelian subgroup of `Aut (H × B)` of order
`p^{d(H) a(B)} ≥ p^{2 a(B)}`; each `φ` kills `Φ(H)`. Difficulty: medium. -/
theorem hom_shifts {H B : Type} [Group H] [Group B] [Finite H] [Finite B] (hp : p.Prime)
    (hH : IsPGroup p H) (hn : ¬ IsMulCommutative H) (hB : ∀ x y : B, x * y = y * x) :
    ∃ F : Subgroup (MulAut (H × B)), IsElemAb p F ∧ p ^ (2 * eaRank p B) ≤ Nat.card F ∧
      ∀ f ∈ F, ∃ φ : H →* B, (∀ x ∈ frattini H, φ x = 1) ∧ ∀ h b, f (h, b) = (h, b * φ h) := by
  sorry

/-! ### Proved glue -/

theorem mem_zTors {N : Subgroup P} {x : P} :
    x ∈ zTors p N ↔ x ∈ N ∧ x ∈ centralizer (N : Set P) ∧ x ^ p = 1 := Iff.rfl

theorem zTors_elemAb (N : Subgroup P) : IsElemAb p (zTors p N) :=
  ⟨fun x hx y hy => mem_centralizer_iff.mp hy.2.1 x hx.1, fun _ hx => hx.2.2⟩

theorem zTors_top_le_center : zTors p (⊤ : Subgroup P) ≤ center P := fun x hx =>
  mem_center_iff.mpr fun g => mem_centralizer_iff.mp hx.2.1 g (Subgroup.mem_top g)

theorem zTors_normal {N : Subgroup P} (hN : N.Normal) : (zTors p N).Normal := by
  constructor
  rintro x ⟨hxN, hxC, hxp⟩ g
  refine ⟨hN.conj_mem x hxN g, ?_, by rw [conj_pow, hxp, mul_one, mul_inv_cancel]⟩
  rw [mem_centralizer_iff]
  intro h hh
  have hh' : g⁻¹ * h * g ∈ (N : Set P) := by simpa using hN.conj_mem h hh g⁻¹
  have := mem_centralizer_iff.mp hxC (g⁻¹ * h * g) hh'
  calc h * (g * x * g⁻¹) = g * (g⁻¹ * h * g * x) * g⁻¹ := by group
    _ = g * (x * (g⁻¹ * h * g)) * g⁻¹ := by rw [this]
    _ = g * x * g⁻¹ * h := by group

theorem finite_mulAut {G : Type} [Group G] [Finite G] : Finite (MulAut G) :=
  Finite.of_injective (fun α : MulAut G => (α : G → G)) (fun _ _ h => MulEquiv.ext (congrFun h))

theorem elemAb_map_hom {G Q : Type} [Group G] [Group Q] (f : G →* Q) {H : Subgroup G}
    (h : IsElemAb p H) : IsElemAb p (H.map f) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, h.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, h.2 x hx, map_one]

theorem eaRank_sub {Q : Type} [Group Q] (e : P ≃* Q) :
    {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} ⊆
      {k : ℕ | ∃ H : Subgroup Q, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  rintro k ⟨H, hH, hc⟩
  exact ⟨H.map e.toMonoidHom, elemAb_map_hom e.toMonoidHom hH, by
    rw [Subgroup.card_map_of_injective e.injective]; exact hc⟩

/-- `a(P)` is an isomorphism invariant. -/
theorem eaRank_congr {Q : Type} [Group Q] (e : P ≃* Q) : eaRank p P = eaRank p Q := by
  unfold eaRank
  rw [Set.Subset.antisymm (eaRank_sub e) (eaRank_sub e.symm)]

theorem card_elemAb_pow {G : Type} [Group G] [Finite G] (hp : p.Prime) {E : Subgroup G}
    (hE : IsElemAb p E) : ∃ n, Nat.card E = p ^ n := by
  haveI := Fact.mk hp
  have hPE : IsPGroup p E := fun g => ⟨1, Subtype.ext (by simp [hE.2 _ g.2])⟩
  exact IsPGroup.iff_card.mp hPE

theorem bdd_eaRank {G : Type} [Group G] [Finite G] (hp : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup G, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.card G, ?_⟩
  rintro k ⟨H, -, hk⟩
  have h1 : k < p ^ k := Nat.lt_pow_self hp.one_lt
  have h2 : Nat.card H ≤ Nat.card G := Subgroup.card_le_card_group H
  omega

theorem le_eaRank {G : Type} [Group G] [Finite G] (hp : p.Prime) {E : Subgroup G}
    (hE : IsElemAb p E) {k : ℕ} (hk : p ^ k ≤ Nat.card E) : k ≤ eaRank p G := by
  obtain ⟨n, hn⟩ := card_elemAb_pow hp hE
  have h1 : k ≤ n := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hn ▸ hk)
  exact h1.trans (le_csSup (bdd_eaRank hp) ⟨E, hE, hn⟩)

theorem exists_maximum {G : Type} [Group G] [Finite G] (hp : p.Prime) :
    ∃ M : Subgroup G, IsMaximum p M := by
  have hne : ({k : ℕ | ∃ H : Subgroup G, IsElemAb p H ∧ Nat.card H = p ^ k}).Nonempty := by
    refine ⟨0, ⊥, ⟨fun x hx y hy => ?_, fun x hx => ?_⟩, by rw [Subgroup.card_bot, pow_zero]⟩
    · rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]
    · rw [Subgroup.mem_bot.mp hx, one_pow]
  obtain ⟨M, hM, hc⟩ := Nat.sSup_mem hne (bdd_eaRank hp)
  exact ⟨M, hM, hc⟩

theorem eq_of_max {G : Type} [Group G] [Finite G] (hp : p.Prime) {M H : Subgroup G}
    (hM : IsMaximum p M) (hH : IsElemAb p H) (hle : M ≤ H) : H = M := by
  obtain ⟨n, hn⟩ := card_elemAb_pow hp hH
  have h1 : n ≤ eaRank p G := le_eaRank hp hH hn.ge
  have h2 : Nat.card H ≤ Nat.card M := by
    rw [hn, hM.2]; exact Nat.pow_le_pow_right hp.pos h1
  exact (Subgroup.eq_of_le_of_card_ge hle h2).symm

theorem mem_sup_comm {G : Type} [Group G] {E F : Subgroup G}
    (hc : ∀ x ∈ E, ∀ y ∈ F, x * y = y * x) {x : G} (hx : x ∈ E ⊔ F) :
    ∃ a ∈ E, ∃ b ∈ F, x = a * b := by
  have comm : ∀ (a : E) (b : F), Commute (E.subtype a) (F.subtype b) :=
    fun a b => hc a a.2 b b.2
  have hx' : x ∈ (MonoidHom.noncommCoprod E.subtype F.subtype comm).range := by
    rw [MonoidHom.noncommCoprod_range, E.range_subtype, F.range_subtype]; exact hx
  obtain ⟨⟨a, b⟩, rfl⟩ := hx'
  exact ⟨a, a.2, b, b.2, rfl⟩

theorem sup_elemAb {G : Type} [Group G] {E F : Subgroup G} (hE : IsElemAb p E)
    (hF : IsElemAb p F) (hc : ∀ x ∈ E, ∀ y ∈ F, x * y = y * x) : IsElemAb p (E ⊔ F) := by
  constructor
  · intro x hx y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_comm hc hx
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_sup_comm hc hy
    have h1 : Commute a (a' * b') :=
      (show Commute a a' from hE.1 a ha a' ha').mul_right (hc a ha b' hb')
    have h2 : Commute b (a' * b') :=
      (show Commute b a' from (hc a' ha' b hb).symm).mul_right (hF.1 b hb b' hb')
    exact h1.mul_left h2
  · intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_comm hc hx
    rw [(show Commute a b from hc a ha b hb).mul_pow, hE.2 a ha, hF.2 b hb, one_mul]

/-- Product formula for commuting subgroups. -/
theorem card_sup_mul_inf {G : Type} [Group G] (E F : Subgroup G)
    (hc : ∀ x ∈ E, ∀ y ∈ F, x * y = y * x) :
    Nat.card (E ⊔ F : Subgroup G) * Nat.card (E ⊓ F : Subgroup G) = Nat.card E * Nat.card F := by
  have comm : ∀ (a : E) (b : F), Commute (E.subtype a) (F.subtype b) :=
    fun a b => hc a a.2 b b.2
  have hr : (MonoidHom.noncommCoprod E.subtype F.subtype comm).range = E ⊔ F := by
    rw [MonoidHom.noncommCoprod_range, E.range_subtype, F.range_subtype]
  have hker : ∀ k : E × F, k ∈ (MonoidHom.noncommCoprod E.subtype F.subtype comm).ker ↔
      (k.1 : G) * (k.2 : G) = 1 := fun _ => MonoidHom.mem_ker
  have hmemF : ∀ k : (MonoidHom.noncommCoprod E.subtype F.subtype comm).ker,
      (((k : E × F).1 : E) : G) ∈ F := by
    intro k
    have h := (hker k).mp k.2
    rw [mul_eq_one_iff_eq_inv.mp h]
    exact F.inv_mem (k : E × F).2.2
  have hk : Nat.card (MonoidHom.noncommCoprod E.subtype F.subtype comm).ker =
      Nat.card (E ⊓ F : Subgroup G) := by
    refine Nat.card_congr
      { toFun := fun k => ⟨(((k : E × F).1 : E) : G), Subgroup.mem_inf.mpr ⟨(k : E × F).1.2, hmemF k⟩⟩
        invFun := fun x => ⟨(⟨x, (Subgroup.mem_inf.mp x.2).1⟩,
          ⟨(x : G)⁻¹, F.inv_mem (Subgroup.mem_inf.mp x.2).2⟩), (hker _).mpr (mul_inv_cancel _)⟩
        left_inv := ?_
        right_inv := fun x => rfl }
    intro k
    obtain ⟨⟨a, b⟩, hk⟩ := k
    have h : (a : G) * b = 1 := (hker _).mp hk
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      show ((a : G))⁻¹ = (b : G)
      exact (eq_inv_of_mul_eq_one_right h).symm
  have hidx : (MonoidHom.noncommCoprod E.subtype F.subtype comm).ker.index =
      Nat.card (MonoidHom.noncommCoprod E.subtype F.subtype comm).range := by
    first
    | exact Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
    | exact (Subgroup.index_ker _).trans (by rw [← MonoidHom.coe_range]; rfl)
  have h1 := (MonoidHom.noncommCoprod E.subtype F.subtype comm).ker.card_mul_index
  rw [hidx, hr, hk, Nat.card_prod] at h1
  rw [mul_comm]; exact h1

theorem lshift_pow {L : Subgroup P} {α : MulAut P} (hα : IsLShift L α) (g : P) (n : ℕ) :
    (α ^ n) g = (α g * g⁻¹) ^ n * g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hα.2 _ (hα.1 g), pow_succ, mul_assoc,
      inv_mul_cancel_right]

/-- L2p4 §3: cocycle automorphisms with values in an elementary abelian `L`, trivial on `L`,
form an elementary abelian group ("composition adds cocycles"). -/
theorem lshift_elemAb {L : Subgroup P} (hL : IsElemAb p L) {D : Subgroup (MulAut P)}
    (hD : ∀ α ∈ D, IsLShift L α) : IsElemAb p D := by
  constructor
  · intro α hα β hβ
    have ha := hD α hα
    have hb := hD β hβ
    ext g
    obtain ⟨c, hc⟩ : ∃ c, c = α g * g⁻¹ := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = β g * g⁻¹ := ⟨_, rfl⟩
    have hcL : c ∈ L := hc ▸ ha.1 g
    have hdL : d ∈ L := hd ▸ hb.1 g
    have hαg : α g = c * g := by rw [hc, inv_mul_cancel_right]
    have hβg : β g = d * g := by rw [hd, inv_mul_cancel_right]
    rw [MulAut.mul_apply, MulAut.mul_apply, hβg, hαg, map_mul, map_mul, ha.2 d hdL, hb.2 c hcL,
      hαg, hβg, ← mul_assoc, ← mul_assoc, hL.1 d hdL c hcL]
  · intro α hα
    ext g
    rw [lshift_pow (hD α hα) g p, hL.2 _ ((hD α hα).1 g), one_mul, MulAut.one_apply]

/-- L2p4 §3: automorphisms shifting `M` only by central elements centralise `I_M`. -/
theorem centralizes_inner {M : Subgroup P} {D : Subgroup (MulAut P)}
    (hD : ∀ α ∈ D, ∀ m ∈ M, α m * m⁻¹ ∈ center P) :
    ∀ α ∈ D, ∀ β ∈ innerOf M, α * β = β * α := by
  intro α hα β hβ
  obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hβ
  have hz := hD α hα m hm
  obtain ⟨z, hz'⟩ : ∃ z, z = α m * m⁻¹ := ⟨_, rfl⟩
  have hαm : α m = z * m := by rw [hz', inv_mul_cancel_right]
  rw [← hz'] at hz
  ext x
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul,
    map_inv, hαm]
  calc z * m * α x * (z * m)⁻¹ = z * (m * α x * m⁻¹) * z⁻¹ := by group
    _ = (m * α x * m⁻¹) * z * z⁻¹ := by rw [← mem_center_iff.mp hz (m * α x * m⁻¹)]
    _ = m * α x * m⁻¹ := by group

theorem innerOf_eq_bot {M : Subgroup P} (h : M ≤ center P) : innerOf M = ⊥ := by
  rw [innerOf, Subgroup.map_eq_bot_iff]
  intro m hm
  rw [MonoidHom.mem_ker]
  ext x
  rw [MulAut.conj_apply, MulAut.one_apply, ← mem_center_iff.mp (h hm) x, mul_inv_cancel_right]

theorem fratTriv_sup {E F : Subgroup (MulAut P)} (hc : ∀ x ∈ E, ∀ y ∈ F, x * y = y * x)
    (hE : FratTriv E) (hF : FratTriv F) : FratTriv (E ⊔ F) := by
  intro γ hγ x
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_comm hc hγ
  have e : (a * b) x * x⁻¹ = a (b x) * (b x)⁻¹ * (b x * x⁻¹) := by
    rw [MulAut.mul_apply]; group
  rw [e]
  exact (frattini P).mul_mem (hE a ha (b x)) (hF b hb x)

/-- Lp5b §1 / L2p4 §3: maximality gives `S = Z(P)[p] ≤ M`. -/
theorem zTors_le_max [Finite P] (hp : p.Prime) {M : Subgroup P} (hM : IsMaximum p M) :
    zTors p (⊤ : Subgroup P) ≤ M := by
  have hc : ∀ x ∈ M, ∀ y ∈ zTors p (⊤ : Subgroup P), x * y = y * x :=
    fun x _ y hy => mem_centralizer_iff.mp hy.2.1 x (Subgroup.mem_top x)
  have := eq_of_max hp hM (sup_elemAb hM.1 (zTors_elemAb ⊤) hc) le_sup_left
  calc zTors p (⊤ : Subgroup P) ≤ M ⊔ zTors p (⊤ : Subgroup P) := le_sup_right
    _ = M := this

/-- L2p4 §3, (6): from `D` centralising `I_M` with `|S| |D ∩ I_M| ≤ |D|`, the elementary abelian
group `I_M D` has order at least `|M| = p^{a(P)}`. -/
theorem assemble [Finite P] (hp : p.Prime) {M : Subgroup P} (hM : IsMaximum p M)
    {D : Subgroup (MulAut P)} (hD : IsElemAb p D)
    (hc : ∀ α ∈ D, ∀ β ∈ innerOf M, α * β = β * α)
    (hcount : sCard p P * Nat.card (D ⊓ innerOf M : Subgroup (MulAut P)) ≤ Nat.card D) :
    IsElemAb p (innerOf M ⊔ D) ∧
      p ^ eaRank p P ≤ Nat.card (innerOf M ⊔ D : Subgroup (MulAut P)) := by
  haveI : Finite (MulAut P) := finite_mulAut
  have hc' : ∀ x ∈ innerOf M, ∀ y ∈ D, x * y = y * x := fun x hx y hy => (hc y hy x hx).symm
  have hI : IsElemAb p (innerOf M) := elemAb_map_hom MulAut.conj hM.1
  refine ⟨sup_elemAb hI hD hc', ?_⟩
  have h1 := card_sup_mul_inf (innerOf M) D hc'
  have h2 := card_inner hp hM
  rw [inf_comm] at h1
  have hpos : 0 < Nat.card (D ⊓ innerOf M : Subgroup (MulAut P)) := Nat.card_pos
  rw [← hM.2, ← h2]
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc Nat.card (innerOf M) * sCard p P * Nat.card (D ⊓ innerOf M : Subgroup (MulAut P))
      = Nat.card (innerOf M) * (sCard p P * Nat.card (D ⊓ innerOf M : Subgroup (MulAut P))) := by
        ring
    _ ≤ Nat.card (innerOf M) * Nat.card D := Nat.mul_le_mul_left _ hcount
    _ = _ := h1.symm

/-- The three-way case split of L2p4 §3 (proved from [A1]–[A6]). Displacements stay in `M`. -/
theorem block [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    {M : Subgroup P} (hM : IsMaximum p M) :
    ∃ D : Subgroup (MulAut P), IsElemAb p D ∧ (∀ α ∈ D, ∀ β ∈ innerOf M, α * β = β * α) ∧
      sCard p P * Nat.card (D ⊓ innerOf M : Subgroup (MulAut P)) ≤ Nat.card D ∧
      ∀ α ∈ D, ∀ g : P, α g * g⁻¹ ∈ M := by
  by_cases hMZ : M ≤ center P
  · obtain ⟨D, hD, hcard, hdisp⟩ := central_shifts hp hP hn
    refine ⟨D, hD, ?_, ?_, fun α hα g => zTors_le_max hp hM (hdisp α hα g)⟩
    · rw [innerOf_eq_bot hMZ]
      intro α _ β hβ
      rw [Subgroup.mem_bot.mp hβ, mul_one, one_mul]
    · rw [innerOf_eq_bot hMZ, inf_bot_eq, Subgroup.card_bot, mul_one]
      exact hcard
  by_cases hMn : M.Normal
  · have hSM : zTors p (⊤ : Subgroup P) < M := by
      refine lt_of_le_of_ne (zTors_le_max hp hM) fun h => hMZ ?_
      rw [← h]; exact zTors_top_le_center
    obtain ⟨lam, hl⟩ := exists_inv_char hp hP hMn
      (zTors_normal (p := p) (N := (⊤ : Subgroup P)) inferInstance) hSM
    obtain ⟨D, hD, hcard⟩ := cocycles_normal hp hP hM hMn lam hl
    have hLe : IsElemAb p (lam.ker.map M.subtype) := by
      constructor
      · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
        exact hM.1.1 x x.2 y y.2
      · rintro _ ⟨x, -, rfl⟩
        exact hM.1.2 x x.2
    refine ⟨D, lshift_elemAb hLe fun α hα => (hD α hα).1, centralizes_inner ?_, ?_, ?_⟩
    · intro α hα m hm
      obtain ⟨-, s, hs, -, hsn⟩ := hD α hα
      have h' : α m * m⁻¹ = _ := hsn ⟨m, hm⟩
      rw [h']
      exact pow_mem hs _
    · calc sCard p P * Nat.card (D ⊓ innerOf M : Subgroup (MulAut P))
          ≤ sCard p P * Nat.card (innerOf M) :=
            Nat.mul_le_mul_left _ (Subgroup.card_le_of_le inf_le_right)
        _ = Nat.card M := by rw [mul_comm]; exact card_inner hp hM
        _ ≤ Nat.card D := hcard
    · intro α hα g
      obtain ⟨x, -, hx⟩ := Subgroup.mem_map.mp ((hD α hα).1.1 g)
      rw [← hx]; exact x.2
  · have hNM : normalClosure (M : Set P) ≠ M := fun h => hMn (h ▸ Subgroup.normalClosure_normal)
    have hMN : M ≤ normalClosure (M : Set P) := Subgroup.le_normalClosure
    have hLN : zTors p (normalClosure (M : Set P)) < normalClosure (M : Set P) := by
      refine lt_of_le_of_ne (fun x hx => hx.1) fun h => hNM ?_
      have hNe : IsElemAb p (normalClosure (M : Set P)) := by
        rw [← h]; exact zTors_elemAb _
      exact eq_of_max hp hM hNe hMN
    have hLM : zTors p (normalClosure (M : Set P)) ≤ M := by
      have hc : ∀ x ∈ M, ∀ y ∈ zTors p (normalClosure (M : Set P)), x * y = y * x :=
        fun x hx y hy => mem_centralizer_iff.mp hy.2.1 x (hMN hx)
      have := eq_of_max hp hM (sup_elemAb hM.1 (zTors_elemAb _) hc) le_sup_left
      calc zTors p (normalClosure (M : Set P)) ≤ M ⊔ zTors p (normalClosure (M : Set P)) :=
            le_sup_right
        _ = M := this
    obtain ⟨lam, hl⟩ := exists_inv_char hp hP Subgroup.normalClosure_normal
      (zTors_normal Subgroup.normalClosure_normal) hLN
    obtain ⟨D, hD, hcard⟩ := cocycles_nonnormal hp hP hM hNM lam hl
    refine ⟨D, lshift_elemAb (zTors_elemAb _) fun α hα => (hD α hα).1, centralizes_inner ?_,
      (inner_meet_nonnormal hp hP hM lam hl D hD).trans hcard,
      fun α hα g => hLM ((hD α hα).1.1 g)⟩
    intro α hα m hm
    obtain ⟨-, s, hs, -, hsn⟩ := hD α hα
    have h' : α m * m⁻¹ = _ := hsn ⟨m, hMN hm⟩
    rw [h']
    exact pow_mem hs _

/-- **[L04] L2p4 §§1–4 (rank monotonicity), Lp5b §1.** -/
theorem rank_mono [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsMulCommutative P) : eaRank p P ≤ eaRank p (MulAut P) := by
  haveI : Finite (MulAut P) := finite_mulAut
  obtain ⟨M, hM⟩ := exists_maximum (G := P) hp
  obtain ⟨D, hD, hc, hcount, -⟩ := block hp hP hn hM
  obtain ⟨hE, hcard⟩ := assemble hp hM hD hc hcount
  exact le_eaRank hp hE hcard

/-- L2p4 §5: with `Z(P)[p] ≤ Φ(P)`, `a(P)` is realised in `Aut P` by automorphisms acting
trivially on `P/Φ(P)` (proved from [A1]–[A8]). -/
theorem rank_mono_strong [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) (hS : SLeFrat p P) :
    ∃ E : Subgroup (MulAut P), IsElemAb p E ∧ p ^ eaRank p P ≤ Nat.card E ∧ FratTriv E := by
  obtain ⟨M, hM⟩ := exists_maximum (G := P) hp
  have hIF : FratTriv (innerOf M) := by
    intro β hβ x
    obtain ⟨m, -, rfl⟩ := Subgroup.mem_map.mp hβ
    rw [MulAut.conj_apply]; exact inner_frat hp hP m x
  have hSF : ∀ y ∈ zTors p (⊤ : Subgroup P), y ∈ frattini P :=
    fun y hy => hS y (zTors_top_le_center hy) hy.2.2
  by_cases hMF : M ≤ frattini P
  · obtain ⟨D, hD, hc, hcount, hdisp⟩ := block hp hP hn hM
    obtain ⟨hE, hcard⟩ := assemble hp hM hD hc hcount
    exact ⟨_, hE, hcard, fratTriv_sup (fun x hx y hy => (hc y hy x hx).symm) hIF
      fun α hα x => hMF (hdisp α hα x)⟩
  · obtain ⟨D, hD, hcard, hdisp, hfix⟩ := char_shifts hp hP hS hMF
    have hc : ∀ α ∈ D, ∀ β ∈ innerOf M, α * β = β * α :=
      centralizes_inner fun α hα m _ => zTors_top_le_center (hdisp α hα m)
    have hbot : D ⊓ innerOf M = ⊥ := by
      rw [eq_bot_iff]
      intro α hα
      obtain ⟨hαD, hαI⟩ := Subgroup.mem_inf.mp hα
      obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hαI
      rw [Subgroup.mem_bot]
      apply hfix _ hαD
      intro m' hm'
      rw [MulAut.conj_apply, hM.1.1 m hm m' hm', mul_inv_cancel_right]
    have hcount : sCard p P * Nat.card (D ⊓ innerOf M : Subgroup (MulAut P)) ≤ Nat.card D := by
      rw [hbot, Subgroup.card_bot, mul_one]; exact hcard
    obtain ⟨hE, hcard'⟩ := assemble hp hM hD hc hcount
    exact ⟨_, hE, hcard', fratTriv_sup (fun x hx y hy => (hc y hy x hx).symm) hIF
      fun α hα x => hSF _ (hdisp α hα x)⟩

/-- `α ↦ α × id`. -/
def liftAut (H B : Type) [Group H] [Group B] : MulAut H →* MulAut (H × B) where
  toFun α := MulEquiv.prodCongr α (MulEquiv.refl B)
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl

theorem liftAut_injective {H B : Type} [Group H] [Group B] :
    Function.Injective (liftAut H B) := by
  intro α β h
  refine MulEquiv.ext fun x => ?_
  have := congrArg (fun f : MulAut (H × B) => (f (x, 1)).1) h
  exact this

theorem liftAut_apply {H B : Type} [Group H] [Group B] (α : MulAut H) (h : H) (b : B) :
    (liftAut H B α) (h, b) = (α h, b) := rfl

theorem eaRank_pos {B : Type} [Group B] [Finite B] [Nontrivial B] (hp : p.Prime)
    (hB : IsPGroup p B) : 1 ≤ eaRank p B := by
  haveI := Fact.mk hp
  obtain ⟨n, hn, hc⟩ := hB.nontrivial_iff_card.mp (inferInstance : Nontrivial B)
  have hdvd : p ∣ Nat.card B := by rw [hc]; exact dvd_pow_self p hn.ne'
  obtain ⟨g, hg⟩ : ∃ g : B, orderOf g = p := by
    first
    | exact exists_prime_orderOf_dvd_card' p hdvd
    | (haveI := Fintype.ofFinite B
       exact exists_prime_orderOf_dvd_card p (by rw [← Nat.card_eq_fintype_card]; exact hdvd))
  have hE : IsElemAb p (zpowers g) := by
    constructor
    · intro x hx y hy
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
      obtain ⟨l, rfl⟩ := mem_zpowers_iff.mp hy
      exact zpow_mul_comm g k l
    · intro x hx
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hg,
        pow_orderOf_eq_one, one_zpow]
  exact le_eaRank hp hE (by rw [Nat.card_zpowers, hg, pow_one])

/-- L2p4 §5 on `H × B` with `Z(H)[p] ≤ Φ(H)`: `a(Aut (H × B)) ≥ a(H) + 2 a(B) > a(H × B)`. -/
theorem strict_core {H B : Type} [Group H] [Group B] [Finite H] [Finite B] [Nontrivial B]
    (hp : p.Prime) (hH : IsPGroup p H) (hn : ¬ IsMulCommutative H) (hS : SLeFrat p H)
    (hB : ∀ x y : B, x * y = y * x) (hBp : IsPGroup p B) :
    eaRank p (H × B) < eaRank p (MulAut (H × B)) := by
  haveI : Finite (MulAut (H × B)) := finite_mulAut
  obtain ⟨E, hE, hEc, hEF⟩ := rank_mono_strong hp hH hn hS
  obtain ⟨F, hF, hFc, hFs⟩ := hom_shifts hp hH hn hB
  have hE' : IsElemAb p (E.map (liftAut H B)) := elemAb_map_hom _ hE
  have hcomm : ∀ x ∈ E.map (liftAut H B), ∀ y ∈ F, x * y = y * x := by
    intro x hx f hf
    obtain ⟨α, hα, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨φ, hφ, hfφ⟩ := hFs f hf
    refine MulEquiv.ext fun x => ?_
    obtain ⟨h, b⟩ := x
    have key : φ (α h) = φ h := by
      have := hφ _ (hEF α hα h)
      rw [map_mul, map_inv, mul_inv_eq_one] at this
      exact this
    rw [MulAut.mul_apply, MulAut.mul_apply, hfφ, liftAut_apply, liftAut_apply, hfφ, key]
  have hdisj : E.map (liftAut H B) ⊓ F = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxE, hxF⟩ := Subgroup.mem_inf.mp hx
    obtain ⟨α, -, rfl⟩ := Subgroup.mem_map.mp hxE
    obtain ⟨φ, -, hfφ⟩ := hFs _ hxF
    rw [Subgroup.mem_bot]
    refine MulEquiv.ext fun x => ?_
    obtain ⟨h, b⟩ := x
    have h1 := hfφ h b
    rw [liftAut_apply] at h1
    have hb1 : b * φ h = b * 1 := by rw [mul_one]; exact ((Prod.ext_iff.mp h1).2).symm
    have hφ1 : φ h = 1 := mul_left_cancel hb1
    rw [liftAut_apply, h1, hφ1, mul_one]
    rfl
  have hcard : Nat.card (E.map (liftAut H B) ⊔ F : Subgroup (MulAut (H × B))) =
      Nat.card E * Nat.card F := by
    have h1 := card_sup_mul_inf (E.map (liftAut H B)) F hcomm
    rw [hdisj, Subgroup.card_bot, mul_one,
      Subgroup.card_map_of_injective liftAut_injective] at h1
    exact h1
  have hle : p ^ (eaRank p H + 2 * eaRank p B) ≤
      Nat.card (E.map (liftAut H B) ⊔ F : Subgroup (MulAut (H × B))) := by
    rw [hcard, pow_add]; exact Nat.mul_le_mul hEc hFc
  have h1 := le_eaRank hp (sup_elemAb hE' hF hcomm) hle
  have h2 := eaRank_prod_le (p := p) (H := H) (B := B) hp
  have h3 := eaRank_pos hp hBp
  omega

/-- **[L06] L2p4 §5 (strictness with an abelian direct factor), Lp5b §1.** -/
theorem rank_strict_of_abelian_factor [Finite P] {H B : Type} [Group H] [Group B] [Finite H]
    [Finite B] [Nontrivial B] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsMulCommutative P) (e : P ≃* H × B) (hB : ∀ x y : B, x * y = y * x) :
    eaRank p P < eaRank p (MulAut P) := by
  obtain ⟨H₀, B₀, iH, iB, fH, fB, ⟨e₀⟩, ntB, hB₀, hn₀, hS₀⟩ := abelian_factor_frat hp hP hn e hB
  rw [eaRank_congr e₀, eaRank_congr (MulAut.congr e₀)]
  have hP₀ : IsPGroup p (H₀ × B₀) := hP.of_equiv e₀
  have hH : IsPGroup p H₀ :=
    hP₀.of_injective (MonoidHom.inl H₀ B₀) (fun a b h => (Prod.ext_iff.mp h).1)
  have hBp : IsPGroup p B₀ :=
    hP₀.of_injective (MonoidHom.inr H₀ B₀) (fun a b h => (Prod.ext_iff.mp h).2)
  exact strict_core hp hH hn₀ hS₀ hB₀ hBp

end ClusterA


end PG

end MO27861Skel
