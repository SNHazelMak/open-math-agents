
theorem comm_congr (e : X ≃* Y) (h : ∀ a b : X, a * b = b * a) : ∀ a b : Y, a * b = b * a := by
  intro a b
  apply e.symm.injective
  rw [map_mul, map_mul, h]

theorem nil_inj (hY : Group.IsNilpotent Y) (f : X →* Y) (hf : Function.Injective f) :
    Group.IsNilpotent X := by
  apply Subgroup.isNilpotent_of_ker_le_center f
  intro x hx
  have h1 : x = 1 := (injective_iff_map_eq_one f).mp hf x (MonoidHom.mem_ker.mp hx)
  rw [h1]
  exact one_mem _

theorem loop_congr {d : ℕ} (e : X ≃* Y) (h : Loop X d) : Loop Y d := by
  obtain ⟨s⟩ := level_congr e (d+1)
  exact ⟨(s.symm.trans h.some).trans e⟩

def Pseq (K P : Type) [Group K] [Group P] : ℕ → Σ H : Type, Group H
  | 0 => ⟨P, inferInstance⟩
  | (i + 1) =>
    letI := (Pseq K P i).2
    ⟨Next K (Pseq K P i).1, inferInstance⟩

abbrev PS (K P : Type) [Group K] [Group P] (i : ℕ) := (Pseq K P i).1
instance psGroup (K P : Type) [Group K] [Group P] (i : ℕ) : Group (PS K P i) := (Pseq K P i).2

theorem ps_finite [Finite K] [Finite P] (i : ℕ) : Finite (PS K P i) := by
  induction i with
  | zero => exact ‹Finite P›
  | succ i ih =>
    change Finite (Next K (PS K P i))
    infer_instance

theorem orbit [Finite K] (hk : IsCompleteGroup K) {d : ℕ} {G N : Type} [Group G] [Group N]
    [Finite N] (hn : Group.IsNilpotent N) (e : G ≃* K × N) (hl : Loop (K × N) d) (i : ℕ) :
    ∃ (X : Type) (_ : Group X), Finite X ∧ Group.IsNilpotent X ∧ Loop (K × X) d ∧
      Nonempty (Level G i ≃* K × X) := by
  induction i with
  | zero => exact ⟨N, inferInstance, inferInstance, hn, hl, ⟨e⟩⟩
  | succ i ih =>
    obtain ⟨X, _, _, hX, hlX, ⟨f⟩⟩ := ih
    obtain ⟨a⟩ := formula hk hX
    obtain ⟨hl', hn'⟩ := step_nil hk hX hlX a
    exact ⟨Next K X, inferInstance, inferInstance, hn', hl', ⟨(MulAut.congr f).trans a⟩⟩

theorem ea_level [Finite K] {L Q R : Type} [Group L] [Group Q] [Group R] [Finite L] [Finite Q]
    [Finite R] (e : L ≃* K × (Q × R)) (ho : Odd (Nat.card R)) :
    eaSize L = eaSize K * eaSize Q := by
  rw [ea_congr e, ea_prod, ea_prod, ea_odd ho, mul_one]

theorem ea_mono [Finite K] (hk : IsCompleteGroup K) (heven : Even (Nat.card (Abelianization K)))
    {d : ℕ} {G N : Type} [Group G] [Group N] [Finite G] [Finite N] (hn : Group.IsNilpotent N)
    (e : G ≃* K × N) (hl : Loop (K × N) d) (i : ℕ) :
    eaSize (Level G i) ≤ eaSize (Level G (i+1)) := by
  obtain ⟨X, _, _, hX, _, ⟨f⟩⟩ := orbit hk hn e hl i
  obtain ⟨a⟩ := formula hk hX
  have : Finite (Level G i) := level_finite (X := G) i
  have : Finite (Level G (i+1)) := level_finite (X := G) (i+1)
  let g : Level G (i+1) ≃* K × Next K X := (MulAut.congr f).trans a
  rw [ea_congr f, ea_congr g, ea_prod, ea_prod]
  exact Nat.mul_le_mul_left _ (weak heven)

theorem claim [Finite K] (hk : IsCompleteGroup K) (heven : Even (Nat.card (Abelianization K)))
    {G : Type} [Group G] [Finite G] [Finite P] [Finite T] (hP : IsPGroup 2 P)
    (hT : Odd (Nat.card T)) (hn : Group.IsNilpotent (P × T)) (e : G ≃* K × (P × T)) {d : ℕ}
    (hl : Loop (K × (P × T)) d)
    (hc : ∀ i < d + 1, eaSize (Level G (i+1)) = eaSize (Level G i)) :
    ∀ i ≤ d + 1, Nonempty (Level G i ≃* K × (PS K P i × Level T i)) ∧ IsPGroup 2 (PS K P i) ∧
      Odd (Nat.card (Level T i)) ∧ Group.IsNilpotent (PS K P i × Level T i) ∧
      Loop (K × (PS K P i × Level T i)) d := by
  intro i
  induction i with
  | zero => intro _; exact ⟨⟨e⟩, hP, hT, hn, hl⟩
  | succ i ih =>
    intro hi
    obtain ⟨⟨f⟩, hPi, hTi, hNi, hli⟩ := ih (by omega)
    have : Finite (PS K P i) := ps_finite i
    have : Finite (Level T i) := level_finite (X := T) i
    have : Finite (Level G i) := level_finite (X := G) i
    have : Finite (Level G (i+1)) := level_finite (X := G) (i+1)
    obtain ⟨a⟩ := formula hk hNi
    obtain ⟨hl1, hN1⟩ := step_nil hk hNi hli a
    obtain ⟨b⟩ := formula hk hN1
    have hN2 := (step_nil hk hN1 hl1 b).2
    obtain ⟨s⟩ := split (K := K) (cop2 hPi hTi)
    have hNP : Group.IsNilpotent (Next K (PS K P i)) := by
      refine nil_inj hN1 (s.symm.toMonoidHom.comp (MonoidHom.inl _ _)) ?_
      intro x y h
      exact congrArg Prod.fst (s.symm.injective h)
    have hQ : IsPGroup 2 (Next K (PS K P i)) := next_two hPi hNP
    obtain ⟨c⟩ := nextCongr (K := K) s.symm
    obtain ⟨g, hg⟩ := nextEmb (K := K) (Next K (PS K P i)) (Next K (Level T i))
    have hNT : Group.IsNilpotent (Next K (Next K (Level T i))) :=
      nil_inj hN2 (c.toMonoidHom.comp g) (c.injective.comp hg)
    obtain ⟨u⟩ := untwist_odd hTi hNT
    let v : Next K (PS K P i × Level T i) ≃* Next K (PS K P i) × MulAut (Level T i) :=
      s.trans (MulEquiv.prodCongr (MulEquiv.refl _) u)
    let w : Level G (i+1) ≃* K × (Next K (PS K P i) × MulAut (Level T i)) :=
      ((MulAut.congr f).trans a).trans (MulEquiv.prodCongr (MulEquiv.refl K) v)
    have hodd : Odd (Nat.card (MulAut (Level T i))) := by
      by_contra hev
      have h1 := hc i (by omega)
      rw [ea_congr w, ea_congr f, ea_prod, ea_prod, ea_prod, ea_prod, ea_odd hTi] at h1
      have h2 := ea_even hev
      have h3 := weak (K := K) (X := PS K P i) heven
      have h4 : 1 ≤ eaSize K := ea_pos
      have h5 : 1 ≤ eaSize (PS K P i) := ea_pos
      have h6 : eaSize (PS K P i) * 1 <
          eaSize (Next K (PS K P i)) * eaSize (MulAut (Level T i)) := by nlinarith
      exact absurd h1 (ne_of_gt (Nat.mul_lt_mul_of_pos_left h6 h4))
    refine ⟨⟨w⟩, hQ, hodd, Group.nilpotent_of_mulEquiv (_h := hN1) v, ?_⟩
    exact loop_congr (MulEquiv.prodCongr (MulEquiv.refl K) v) hl1

theorem fixP [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K))) (n : ℕ)
    (hn : 2 ≤ n) (h2 : ∀ i ≤ n, IsPGroup 2 (PS K P i))
    (hea : ∀ i < n, eaSize (PS K P (i+1)) = eaSize (PS K P i))
    (hper : Nonempty (PS K P n ≃* P)) : Nonempty (PS K P 1 ≃* P) := by
  have fin := ps_finite (K := K) (P := P)
  by_cases hab : ∀ a b : P, a * b = b * a
  · exact abelian_fixed heven (h2 0 (by omega)) hab (h2 1 (by omega))
      (le_of_eq (hea 0 (by omega)))
  by_cases hab1 : ∀ a b : PS K P 1, a * b = b * a
  · exfalso
    have key : ∀ j, 1 ≤ j → j ≤ n →
        (∀ a b : PS K P j, a * b = b * a) ∧ Nonempty (PS K P j ≃* PS K P 1) := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro _ hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact ⟨hab1, ⟨MulEquiv.refl _⟩⟩
        obtain ⟨habj, ⟨r⟩⟩ := ih hj0 (by omega)
        have := fin j
        obtain ⟨t⟩ := abelian_fixed (K := K) heven (h2 j (by omega)) habj (h2 (j+1) hj)
          (le_of_eq (hea j (by omega)))
        exact ⟨comm_congr t.symm habj, ⟨t.trans r⟩⟩
    obtain ⟨habn, -⟩ := key n (by omega) le_rfl
    obtain ⟨q⟩ := hper
    exact hab (comm_congr q habn)
  · exfalso
    push Not at hab hab1
    have h := strict (K := K) heven (h2 0 (by omega)) (h2 1 (by omega)) hab hab1
    have h' : eaSize (PS K P 2) = eaSize (PS K P 1) := hea 1 (by omega)
    change eaSize (PS K P 1) < eaSize (PS K P 2) at h
    omega

theorem twist_main [Finite K] (hk : IsCompleteGroup K)
    (heven : Even (Nat.card (Abelianization K))) {G : Type} [Group G] (hG : OnCycle G)
    [Finite P] [Finite T] (hP : IsPGroup 2 P) (hT : Odd (Nat.card T))
    (hn : Group.IsNilpotent (P × T)) (e : G ≃* K × (P × T)) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ p ≠ 2 ∧ OnCycle H ∧ IsPGroup p H := by
  obtain ⟨hfin, hem, n, hn2, ⟨r⟩⟩ := hG
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hl : Loop (K × (P × T)) d := by
    obtain ⟨s⟩ := level_congr e (d+1)
    exact ⟨s.symm.trans (r.trans e)⟩
  have hmono : ∀ i, eaSize (Level G i) ≤ eaSize (Level G (i+1)) := ea_mono hk heven hn e hl
  have hper : eaSize (Level G (d+1)) = eaSize (Level G 0) := by
    have : Finite (Level G (d+1)) := level_finite (X := G) _
    have : Finite (Level G 0) := hfin
    exact ea_congr r
  have hc : ∀ i < d + 1, eaSize (Level G (i+1)) = eaSize (Level G i) := by
    have hmon : Monotone (fun i => eaSize (Level G i)) := monotone_nat_of_le_succ hmono
    intro i hi
    have a1 : eaSize (Level G (i+1)) ≤ eaSize (Level G (d+1)) := hmon (show i + 1 ≤ d + 1 by omega)
    have a2 : eaSize (Level G 0) ≤ eaSize (Level G i) := hmon (Nat.zero_le i)
    have a3 := hmono i
    omega
  have hcl := claim hk heven hP hT hn e hl hc
  have hea : ∀ i < d + 1, eaSize (PS K P (i+1)) = eaSize (PS K P i) := by
    intro i hi
    obtain ⟨⟨f₀⟩, -, hT₀, -, -⟩ := hcl i (by omega)
    obtain ⟨⟨f₁⟩, -, hT₁, -, -⟩ := hcl (i+1) (by omega)
    have : Finite (PS K P i) := ps_finite i
    have : Finite (PS K P (i+1)) := ps_finite (i+1)
    have : Finite (Level T i) := level_finite (X := T) i
    have : Finite (Level T (i+1)) := level_finite (X := T) (i+1)
    have : Finite (Level G i) := level_finite (X := G) i
    have : Finite (Level G (i+1)) := level_finite (X := G) (i+1)
    have h := hc i hi
    rw [ea_level f₀ hT₀, ea_level f₁ hT₁] at h
    exact Nat.eq_of_mul_eq_mul_left ea_pos h
  obtain ⟨⟨fn⟩, hPn, hTn, -, -⟩ := hcl (d+1) le_rfl
  have : Finite (PS K P (d+1)) := ps_finite _
  have : Finite (Level T (d+1)) := level_finite (X := T) _
  obtain ⟨q⟩ := cancel hk hn ((fn.symm.trans r).trans e)
  obtain ⟨qT⟩ := bin_extract q (cop2 hP hTn) (cop2 hPn hT)
  obtain ⟨qP⟩ := bin_extract ((MulEquiv.prodComm.trans q).trans MulEquiv.prodComm)
    (cop2 hPn hT).symm (cop2 hP hTn).symm
  have h2 : ∀ i ≤ d + 1, IsPGroup 2 (PS K P i) := fun i hi => (hcl i hi).2.1
  obtain ⟨p1⟩ := fixP heven (d+1) hn2 h2 hea ⟨qP⟩
  have hemT : IsEmpty (MulAut T ≃* T) := by
    obtain ⟨⟨f1⟩, -⟩ := hcl 1 (by omega)
    refine ⟨fun t => hem.false ?_⟩
    exact f1.trans ((MulEquiv.prodCongr (MulEquiv.refl K) (MulEquiv.prodCongr p1 t)).trans e.symm)
  have hTc : OnCycle T := ⟨inferInstance, hemT, d+1, hn2, ⟨qT⟩⟩
  have hTn' : Group.IsNilpotent T :=
    Group.nilpotent_of_surjective (h := hn) (MonoidHom.snd P T) Prod.snd_surjective
  obtain ⟨p, H, _, hp, hpd, hH, hpH⟩ := nil_case' hTn' hTc
  refine ⟨p, H, inferInstance, hp, ?_, hH, hpH⟩
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr hT) (even_iff_two_dvd.mpr hpd)

end Twist

theorem twist_to_odd (G K N : Type) [Group G] [Group K] [Group N] (hG : OnCycle G)
    (hd : DirectShape G K N) (heven : Even (Nat.card (Abelianization K))) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ p ≠ 2 ∧ OnCycle H ∧ IsPGroup p H := by
  obtain ⟨⟨e⟩, hk, hn⟩ := hd
  have : Finite G := hG.1
  have : Finite (K × N) := Finite.of_equiv G e.toEquiv
  have : Finite K := Finite.of_surjective _ (Prod.fst_surjective (α := K) (β := N))
  have : Finite N := Finite.of_surjective _ (Prod.snd_surjective (α := K) (β := N))
  obtain ⟨P, T, _, _, _, _, hP, hT, ⟨eN⟩⟩ := Twist.decomp hn
  have hPT : Group.IsNilpotent (P × T) := Group.nilpotent_of_mulEquiv (_h := hn) eN
  exact Twist.twist_main hk heven hG hP hT hPT (e.trans (MulEquiv.prodCongr (MulEquiv.refl K) eN))
