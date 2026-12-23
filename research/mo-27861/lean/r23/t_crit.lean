
abbrev C2 := Multiplicative (ZMod 2)

theorem c2_card : Nat.card C2 = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

theorem c2_sq (a : C2) : a * a = 1 := by
  revert a; decide

theorem c2_cases (a : C2) : a = 1 ∨ a = Multiplicative.ofAdd 1 := by
  revert a; decide

theorem pow_mod_two {g : X} (hg : g * g = 1) (n : ℕ) : g ^ n = g ^ (n % 2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, sq, hg, one_pow, mul_one]

def c2pow (g : X) (hg : g * g = 1) : C2 →* X where
  toFun a := g ^ (Multiplicative.toAdd a).val
  map_one' := pow_zero g
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_mod_two hg, pow_add]

theorem c2pow_apply (g : X) (hg : g * g = 1) (a : C2) :
    c2pow g hg a = g ^ (Multiplicative.toAdd a).val := rfl

theorem c2pow_gen (g : X) (hg : g * g = 1) : c2pow g hg (Multiplicative.ofAdd 1) = g :=
  pow_one g

theorem chi_exists [Finite K] (heven : Even (Nat.card (Abelianization K))) :
    ∃ χ : K →* C2, Function.Surjective χ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hof : Function.Surjective (Abelianization.of : K →* Abelianization K) :=
    fun q => Quot.inductionOn q fun a => ⟨a, rfl⟩
  have : Finite (Abelianization K) := Finite.of_surjective _ hof
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := Abelianization K) 2
    (even_iff_two_dvd.mp heven)
  let sq : Abelianization K →* Abelianization K := powMonoidHom 2
  have hni : ¬ Function.Injective sq := by
    intro h
    have h1 : a = 1 := h (by
      show a ^ 2 = (1 : Abelianization K) ^ 2
      rw [← ha, pow_orderOf_eq_one, one_pow])
    rw [h1, orderOf_one] at ha
    omega
  have hR : sq.range ≠ ⊤ := by
    intro h
    exact hni (Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp h))
  have : Nontrivial (Abelianization K ⧸ sq.range) := not_subsingleton_iff_nontrivial.mp
    (fun h => hR (QuotientGroup.subgroup_eq_top_of_subsingleton _ h))
  have hp : IsPGroup 2 (Abelianization K ⧸ sq.range) := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨1, ?_⟩
    rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨b, rfl⟩
  obtain ⟨f, hf⟩ := primeQuotient hp c2_card
  exact ⟨(f.comp (QuotientGroup.mk' sq.range)).comp Abelianization.of,
    hf.comp ((QuotientGroup.mk'_surjective _).comp hof)⟩

theorem action_apply_coe (a : MulAut X) (m : Shear K X) (k : K) :
    ((action K X a m) k : X) = a (m k) := rfl

theorem action_conj (x : X) (m : Shear K X) : action K X (MulAut.conj x) m = m :=
  MonoidHom.ext fun k => Subtype.ext (by
    rw [action_apply_coe, MulAut.conj_apply, Subgroup.mem_center_iff.mp (m k).2 x,
      mul_inv_cancel_right])

theorem comm_inl_inr (a : MulAut X) (m : Shear K X) (h : action K X a m = m) :
    Commute (SemidirectProduct.inl m : Next K X) (SemidirectProduct.inr a) := by
  show (SemidirectProduct.inl m : Next K X) * SemidirectProduct.inr a =
    SemidirectProduct.inr a * SemidirectProduct.inl m
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
    simp [h]
  · simp [SemidirectProduct.mul_right]

section Crit
variable (χ : K →* C2)

def ush (z : X) (hz : z ∈ center X) (hzz : z * z = 1) : Shear K X :=
  (c2pow (⟨z, hz⟩ : center X) (Subtype.ext hzz)).comp χ

theorem ush_apply (z : X) (hz : z ∈ center X) (hzz : z * z = 1) (k : K) :
    (ush χ z hz hzz k : X) = z ^ (Multiplicative.toAdd (χ k)).val := by
  show (((⟨z, hz⟩ : center X) ^ (Multiplicative.toAdd (χ k)).val : center X) : X) = _
  rw [SubmonoidClass.coe_pow]

theorem ush_ne_one (hχ : Function.Surjective χ) (z : X) (hz : z ∈ center X)
    (hzz : z * z = 1) (hne : z ≠ 1) : ush χ z hz hzz ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := hχ (Multiplicative.ofAdd 1)
  have := congrArg (fun m : Shear K X => (m k : X)) h
  simp only [ush_apply, hk] at this
  exact hne ((pow_one z).symm.trans this)

def ushHom (S : Subgroup X) (hSc : S ≤ center X) (hS : IsEl S) : S →* Shear K X where
  toFun s := ush χ s (hSc s.2) (hS s s.2)
  map_one' := MonoidHom.ext fun k => Subtype.ext (by
    rw [ush_apply]
    exact one_pow _)
  map_mul' s t := MonoidHom.ext fun k => Subtype.ext (by
    refine (ush_apply χ _ _ _ k).trans ?_
    rw [MonoidHom.mul_apply, Subgroup.coe_mul, Subgroup.coe_mul, ush_apply, ush_apply]
    exact (Commute.mul_pow (Subgroup.mem_center_iff.mp (hSc t.2) s) _))

theorem ushHom_apply (S : Subgroup X) (hSc : S ≤ center X) (hS : IsEl S) (s : S) (k : K) :
    (ushHom χ S hSc hS s k : X) = (s : X) ^ (Multiplicative.toAdd (χ k)).val :=
  ush_apply χ (s : X) (hSc s.2) (hS s s.2) k

def psi (E : Subgroup X) (hE : IsEl E) : (E ⊓ center X : Subgroup X) × E →* Next K X :=
  MonoidHom.noncommCoprod
    (SemidirectProduct.inl.comp
      (ushHom χ (E ⊓ center X) inf_le_right (fun x hx => hE x hx.1)))
    (SemidirectProduct.inr.comp (MulAut.conj.comp E.subtype))
    (fun _ _ => comm_inl_inr _ _ (action_conj _ _))

theorem psi_apply (E : Subgroup X) (hE : IsEl E) (a : (E ⊓ center X : Subgroup X) × E) :
    psi χ E hE a = SemidirectProduct.inl
      (ushHom χ (E ⊓ center X) inf_le_right (fun x hx => hE x hx.1) a.1) *
      SemidirectProduct.inr (MulAut.conj (a.2 : X)) := rfl

theorem psi_el (E : Subgroup X) (hE : IsEl E) : IsEl (psi χ E hE).range := by
  rintro _ ⟨a, rfl⟩
  rw [← map_mul]
  have : a * a = 1 := Prod.ext (Subtype.ext (hE _ a.1.2.1)) (Subtype.ext (hE _ a.2.2))
  rw [this, map_one]

theorem psi_card [Finite X] (hχ : Function.Surjective χ) (E : Subgroup X) (hE : IsEl E) :
    Nat.card E ≤ Nat.card (psi χ E hE).range := by
  let Ψ := psi χ E hE
  have h1 : Nat.card ((E ⊓ center X : Subgroup X) × E) = Nat.card Ψ.ker * Nat.card Ψ.range := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have hker : ∀ a : (E ⊓ center X : Subgroup X) × E, Ψ a = 1 →
      a.1 = 1 ∧ (a.2 : X) ∈ center X := by
    intro a h
    have hl := congrArg SemidirectProduct.left h
    have hr := congrArg SemidirectProduct.right h
    rw [psi_apply] at hl hr
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, map_one,
      mul_one, SemidirectProduct.one_left] at hl
    simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, one_mul, SemidirectProduct.one_right] at hr
    constructor
    · by_contra hne
      exact ush_ne_one χ hχ (a.1 : X) a.1.2.2 (hE _ a.1.2.1) (fun h' => hne (Subtype.ext h')) hl
    · rw [Subgroup.mem_center_iff]
      intro y
      have := DFunLike.congr_fun hr y
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
  let g : Ψ.ker → (E ⊓ center X : Subgroup X) := fun a =>
    ⟨(a.1.2 : X), a.1.2.2, (hker a.1 a.2).2⟩
  have hg : Function.Injective g := by
    intro a b hab
    have h' : (a.1.2 : X) = b.1.2 := by
      have := congrArg Subtype.val hab
      exact this
    apply Subtype.ext
    apply Prod.ext
    · rw [(hker a.1 a.2).1, (hker b.1 b.2).1]
    · exact Subtype.ext h'
  have h2 := Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod] at h1
  have hpos : 0 < Nat.card (E ⊓ center X : Subgroup X) := Nat.card_pos
  by_contra hlt
  push Not at hlt
  have := Nat.mul_lt_mul_of_le_of_lt h2 hlt Nat.card_pos
  rw [← h1] at this
  exact lt_irrefl _ this

end Crit

theorem weak [Finite K] [Finite X] (heven : Even (Nat.card (Abelianization K))) :
    eaSize X ≤ eaSize (Next K X) := by
  obtain ⟨χ, hχ⟩ := chi_exists heven
  obtain ⟨E, hE, hc⟩ := ea_spec (X := X)
  rw [← hc]
  exact (psi_card χ hχ E hE).trans (le_ea _ (psi_el χ E hE))

theorem ext2 [Finite Y] (R : Subgroup Y) (hR : IsEl R) (t : Y) (ht : t * t = 1)
    (hc : ∀ r ∈ R, Commute r t) (hn : t ∉ R) : 2 * Nat.card R ≤ eaSize Y := by
  let f : R × C2 →* Y := MonoidHom.noncommCoprod R.subtype (c2pow t ht)
    (fun r b => (hc r r.2).pow_right _)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨r, b⟩ h
    change (r : Y) * c2pow t ht b = 1 at h
    rcases c2_cases b with rfl | rfl
    · rw [map_one, mul_one] at h
      exact Prod.ext (Subtype.ext h) rfl
    · exfalso
      rw [c2pow_gen] at h
      apply hn
      rw [eq_inv_of_mul_eq_one_right h]
      exact R.inv_mem r.2
  have := le_ea_hom (fun a => Prod.ext (el_of_isEl hR a.1) (c2_sq a.2)) f hf
  rwa [Nat.card_prod, c2_card, mul_comm] at this

theorem crit [Finite K] [Finite X] (χ : K →* C2) (hχ : Function.Surjective χ)
    (E : Subgroup X) (hE : IsEl E) (τ : MulAut X) (hτ : τ * τ = 1)
    (hfix : ∀ x ∈ E, x ∈ center X → τ x = x)
    (hcomm : ∀ x ∈ E, Commute τ (MulAut.conj x))
    (hout : ∀ x ∈ E, τ ≠ MulAut.conj x) : 2 * Nat.card E ≤ eaSize (Next K X) := by
  refine le_trans (Nat.mul_le_mul_left 2 (psi_card χ hχ E hE))
    (ext2 _ (psi_el χ E hE) (SemidirectProduct.inr τ) (by rw [← map_mul, hτ, map_one]) ?_ ?_)
  · rintro _ ⟨a, rfl⟩
    rw [psi_apply]
    apply Commute.mul_left
    · exact comm_inl_inr τ _ (MonoidHom.ext fun k => Subtype.ext (by
          rw [action_apply_coe]
          have h := ushHom_apply χ (E ⊓ center X) inf_le_right (fun x hx => hE x hx.1) a.1 k
          refine (congrArg τ h).trans (Eq.trans ?_ h.symm)
          rw [map_pow, hfix _ a.1.2.1 a.1.2.2]))
    · exact ((hcomm a.2 a.2.2).symm).map SemidirectProduct.inr
  · rintro ⟨⟨s, e⟩, h⟩
    apply hout e e.2
    have := congrArg SemidirectProduct.right h
    rw [psi_apply] at this
    simpa [SemidirectProduct.mul_right] using this.symm
