
theorem el_aut3 [Finite P] (hab : ∀ a b : P, a * b = b * a)
    (hel : ∀ x : P, x * x = 1) (h4 : 2 < Nat.card P) :
    ∃ σ : MulAut P, σ ≠ 1 ∧ σ ^ 3 = 1 := by
  let _ : CommGroup P := { (inferInstance : Group P) with mul_comm := hab }
  have hadd : ∀ v : Additive P, v + v = 0 := fun v => hel v.toMul
  let _ : Module (ZMod 2) (Additive P) :=
    AddCommGroup.zmodModule (n := 2) (fun v => by rw [two_nsmul]; exact hadd v)
  have hcard : Nat.card (Additive P) = 2 ^ Module.finrank (ZMod 2) (Additive P) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hn : 2 ≤ Module.finrank (ZMod 2) (Additive P) := by
    by_contra hlt
    push Not at hlt
    have : Nat.card (Additive P) ≤ 2 := by
      rw [hcard]; interval_cases (Module.finrank (ZMod 2) (Additive P)) <;> norm_num
    exact absurd h4 (by rw [not_lt]; exact this)
  set n := Module.finrank (ZMod 2) (Additive P) with hn_def
  let b := Module.finBasis (ZMod 2) (Additive P)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let g : Fin n → Additive P := fun i =>
    if i = i0 then b i1 else if i = i1 then b i0 + b i1 else b i
  let f : Additive P →ₗ[ZMod 2] Additive P := b.constr (ZMod 2) g
  have hf : ∀ i, f (b i) = g i := fun i => b.constr_basis (ZMod 2) g i
  have hf0 : f (b i0) = b i1 := by rw [hf]; simp [g]
  have hf1 : f (b i1) = b i0 + b i1 := by rw [hf]; simp [g, h01.symm]
  have hfi : ∀ i, i ≠ i0 → i ≠ i1 → f (b i) = b i := by
    intro i h0 h1; rw [hf]; simp [g, h0, h1]
  have hf01 : f (b i0 + b i1) = b i0 := by
    rw [map_add, hf0, hf1, ← add_assoc, add_comm (b i1) (b i0), add_assoc, hadd, add_zero]
  have hf3 : ∀ v, f (f (f v)) = v := by
    have : f ∘ₗ f ∘ₗ f = LinearMap.id := by
      refine b.ext fun i => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases h0 : i = i0
      · subst h0
        rw [hf0, hf1, hf01]
      by_cases h1 : i = i1
      · subst h1
        rw [hf1, hf01, hf0]
      · rw [hfi i h0 h1, hfi i h0 h1, hfi i h0 h1]
    intro v
    exact LinearMap.congr_fun this v
  let σ : MulAut P :=
    { toFun := fun x => (f (Additive.ofMul x)).toMul
      invFun := fun x => (f (f (Additive.ofMul x))).toMul
      left_inv := fun x => by simp [hf3]
      right_inv := fun x => by simp [hf3]
      map_mul' := fun x y => by simp [map_add] }
  refine ⟨σ, fun h => ?_, ?_⟩
  · have h' := congrArg (fun s : MulAut P => s (b i0).toMul) h
    simp only [MulAut.one_apply] at h'
    have : f (b i0) = b i0 := by
      have := congrArg Additive.ofMul h'
      simpa [σ] using this
    rw [hf0] at this
    exact h01 (b.injective this).symm
  · ext x
    simp [pow_succ, σ, hf3]

theorem no_aut3 [Finite P] (hQ : IsPGroup 2 (Next K P)) (σ : MulAut P) (h3 : σ ^ 3 = 1) :
    σ = 1 := by
  obtain ⟨k, hk⟩ := hQ (SemidirectProduct.inr σ)
  rw [← map_pow] at hk
  have hk' : σ ^ 2 ^ k = 1 :=
    SemidirectProduct.inr_injective (hk.trans (map_one _).symm)
  have := Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right k (by norm_num : Nat.Coprime 3 2))
    (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one hk')
  exact orderOf_eq_one_iff.mp this

def invAut (hab : ∀ a b : P, a * b = b * a) : MulAut P where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x
  right_inv x := inv_inv x
  map_mul' x y := by rw [mul_inv_rev]; exact hab _ _

theorem abel_nonel [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hab : ∀ a b : P, a * b = b * a) (x0 : P) (hx0 : x0 * x0 ≠ 1) :
    2 * eaSize P ≤ eaSize (Next K P) := by
  obtain ⟨χ, hχ⟩ := chi_exists heven
  obtain ⟨E, hE, hc⟩ := ea_spec (X := P)
  rw [← hc]
  have hconj : ∀ x : P, MulAut.conj x = 1 := fun x => MulEquiv.ext fun y => by
    rw [MulAut.conj_apply, MulAut.one_apply, hab x y, mul_assoc, mul_inv_cancel, mul_one]
  refine crit χ hχ E hE (invAut hab) ?_ ?_ ?_ ?_
  · exact MulEquiv.ext fun y => by show (y⁻¹)⁻¹ = y; exact inv_inv y
  · intro x hx _
    show x⁻¹ = x
    exact (eq_inv_of_mul_eq_one_left (hE x hx)).symm
  · intro x _
    rw [hconj]
    exact Commute.one_right _
  · intro x _ h
    rw [hconj] at h
    have h' : x0⁻¹ = x0 := congrArg (fun s : MulAut P => s x0) h
    apply hx0
    calc x0 * x0 = x0⁻¹ * x0 := by rw [h']
      _ = 1 := inv_mul_cancel x0

theorem ea_le_card [Finite X] : eaSize X ≤ Nat.card X := by
  obtain ⟨H, _, hc⟩ := ea_spec (X := X)
  rw [← hc]
  exact H.card_le_card_group

theorem aut_triv_of_card_le_two [Finite P] (h : Nat.card P ≤ 2) (a : MulAut P) : a = 1 := by
  ext x
  rw [MulAut.one_apply]
  have hpos : 0 < Nat.card P := Nat.card_pos
  rcases (show Nat.card P = 1 ∨ Nat.card P = 2 by omega) with h1 | h2
  · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Subsingleton.elim _ _
  · obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (1 : P)).mp h2
    by_cases hx : x = 1
    · rw [hx, map_one]
    · have hax : a x ≠ 1 := fun h => hx (by rwa [map_eq_one_iff _ a.injective] at h)
      rw [hy _ hax, hy _ hx]

theorem abelian_fixed [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hP : IsPGroup 2 P) (hab : ∀ a b : P, a * b = b * a) (hQ : IsPGroup 2 (Next K P))
    (hle : eaSize (Next K P) ≤ eaSize P) : Nonempty (Next K P ≃* P) := by
  by_cases hel : ∀ x : P, x * x = 1
  swap
  · exfalso
    push Not at hel
    obtain ⟨x0, hx0⟩ := hel
    have h1 := abel_nonel heven hab x0 hx0 (K := K)
    have h2 := ea_pos (X := P)
    omega
  have hle2 : Nat.card P ≤ 2 := by
    by_contra h4
    push Not at h4
    obtain ⟨σ, hσ, h3⟩ := el_aut3 hab hel h4
    exact hσ (no_aut3 hQ σ h3)
  have htriv := aut_triv_of_card_le_two hle2
  have hNel : ∀ g : Next K P, g * g = 1 := by
    intro g
    have hr : g.right = 1 := htriv _
    refine SemidirectProduct.ext ?_ ?_
    · rw [SemidirectProduct.mul_left, hr, map_one, MulAut.one_apply, SemidirectProduct.one_left]
      exact MonoidHom.ext fun k => Subtype.ext (hel _)
    · rw [SemidirectProduct.mul_right, hr, mul_one, SemidirectProduct.one_right]
  have hPel : eaSize P = Nat.card P := le_antisymm ea_le_card (by
    have := le_ea (⊤ : Subgroup P) (fun x _ => hel x)
    rwa [Subgroup.card_top] at this)
  have hNc : Nat.card (Next K P) = Nat.card P := by
    have h1 := le_ea (⊤ : Subgroup (Next K P)) (fun x _ => hNel x)
    rw [Subgroup.card_top] at h1
    have h2 := weak heven (K := K) (X := P)
    have h3 := ea_le_card (X := Next K P)
    omega
  have hpos : 0 < Nat.card P := Nat.card_pos
  rcases (show Nat.card P = 1 ∨ Nat.card P = 2 by omega) with h1 | h2
  · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp h1).1
    have : Subsingleton (Next K P) := (Nat.card_eq_one_iff_unique.mp (hNc.trans h1)).1
    exact ⟨mulEquivOfCyclicCardEq hNc⟩
  · exact ⟨mulEquivOfPrimeCardEq (p := 2) (hNc.trans h2) h2⟩
