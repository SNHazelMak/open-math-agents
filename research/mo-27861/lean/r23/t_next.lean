
theorem hom_triv {A C : Type} [Group A] [Group C] [Finite A] [Finite C] (f : A →* C)
    (cop : (Nat.card A).Coprime (Nat.card C)) (x : A) : f x = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    ((orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)) (orderOf_dvd_natCard (f x)))

theorem nextCongr (e : X ≃* Y) : Nonempty (Next K X ≃* Next K Y) :=
  ⟨SemidirectProduct.congr (Subgroup.centerCongr e).monoidHomCongrRight (MulAut.congr e)
    (fun g => by
      refine MulEquiv.ext fun u => MonoidHom.ext fun k => Subtype.ext ?_
      change e (g (u k : X)) = e (g (e.symm (e (u k : X))))
      rw [MulEquiv.symm_apply_apply])⟩

def pairS (u : Shear K X) (v : Shear K Y) : Shear K (X × Y) where
  toFun k := ⟨((u k : X), (v k : Y)), by
    rw [Subgroup.center_prod]; exact Subgroup.mem_prod.mpr ⟨(u k).2, (v k).2⟩⟩
  map_one' := Subtype.ext (Prod.ext (by simp) (by simp))
  map_mul' a b := Subtype.ext (Prod.ext (by simp) (by simp))

def pairN : Next K X × Next K Y →* Next K (X × Y) where
  toFun z := ⟨pairS z.1.left z.2.left, MulEquiv.prodCongr z.1.right z.2.right⟩
  map_one' := SemidirectProduct.ext (MonoidHom.ext fun _ => Subtype.ext rfl)
    (MulEquiv.ext fun _ => rfl)
  map_mul' _ _ := SemidirectProduct.ext (MonoidHom.ext fun _ => Subtype.ext rfl)
    (MulEquiv.ext fun _ => rfl)

theorem pairN_inj : Function.Injective (pairN (K := K) (X := X) (Y := Y)) := by
  rintro ⟨⟨u, a⟩, ⟨v, b⟩⟩ ⟨⟨u', a'⟩, ⟨v', b'⟩⟩ h
  have hl : ∀ k, (u k : X) = u' k ∧ (v k : Y) = v' k := fun k =>
    Prod.ext_iff.mp (congrArg Subtype.val (DFunLike.congr_fun (congrArg SemidirectProduct.left h) k))
  have hr : ∀ x y, (a x, b y) = (a' x, b' y) := fun x y =>
    DFunLike.congr_fun (congrArg SemidirectProduct.right h) (x, y)
  refine Prod.ext (SemidirectProduct.ext ?_ ?_) (SemidirectProduct.ext ?_ ?_)
  · exact MonoidHom.ext fun k => Subtype.ext (hl k).1
  · exact MulEquiv.ext fun x => (Prod.ext_iff.mp (hr x 1)).1
  · exact MonoidHom.ext fun k => Subtype.ext (hl k).2
  · exact MulEquiv.ext fun y => (Prod.ext_iff.mp (hr 1 y)).2

theorem pairN_surj [Finite X] [Finite Y] (cop : (Nat.card X).Coprime (Nat.card Y)) :
    Function.Surjective (pairN (K := K) (X := X) (Y := Y)) := by
  rintro ⟨w, g⟩
  have h2 (g : MulAut (X × Y)) (x : X) : (g (x, 1)).2 = 1 :=
    hom_triv ((MonoidHom.snd X Y).comp (g.toMonoidHom.comp (MonoidHom.inl X Y))) cop x
  have h1 (g : MulAut (X × Y)) (y : Y) : (g (1, y)).1 = 1 :=
    hom_triv ((MonoidHom.fst X Y).comp (g.toMonoidHom.comp (MonoidHom.inr X Y))) cop.symm y
  let a : MulAut X :=
    { toFun := fun x => (g (x, 1)).1
      invFun := fun x => (g.symm (x, 1)).1
      left_inv := by
        intro x
        have : ((g (x, 1)).1, (1 : Y)) = g (x, 1) := Prod.ext rfl (h2 g x).symm
        simp only [this, MulEquiv.symm_apply_apply]
      right_inv := by
        intro x
        have : ((g.symm (x, 1)).1, (1 : Y)) = g.symm (x, 1) := Prod.ext rfl (h2 g.symm x).symm
        simp only [this, MulEquiv.apply_symm_apply]
      map_mul' := by
        intro x y
        have : ((x * y : X), (1 : Y)) = (x, 1) * (y, 1) := by simp
        simp only [this, map_mul, Prod.fst_mul] }
  let b : MulAut Y :=
    { toFun := fun y => (g (1, y)).2
      invFun := fun y => (g.symm (1, y)).2
      left_inv := by
        intro y
        have : ((1 : X), (g (1, y)).2) = g (1, y) := Prod.ext (h1 g y).symm rfl
        simp only [this, MulEquiv.symm_apply_apply]
      right_inv := by
        intro y
        have : ((1 : X), (g.symm (1, y)).2) = g.symm (1, y) := Prod.ext (h1 g.symm y).symm rfl
        simp only [this, MulEquiv.apply_symm_apply]
      map_mul' := by
        intro x y
        have : ((1 : X), (x * y : Y)) = (1, x) * (1, y) := by simp
        simp only [this, map_mul, Prod.snd_mul] }
  have hw (k : K) : (w k : X × Y) ∈ (center X).prod (center Y) := by
    rw [← Subgroup.center_prod]; exact (w k).2
  let u : Shear K X :=
    { toFun := fun k => ⟨(w k : X × Y).1, (Subgroup.mem_prod.mp (hw k)).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp) }
  let v : Shear K Y :=
    { toFun := fun k => ⟨(w k : X × Y).2, (Subgroup.mem_prod.mp (hw k)).2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp) }
  refine ⟨(⟨u, a⟩, ⟨v, b⟩), SemidirectProduct.ext (MonoidHom.ext fun k => Subtype.ext rfl)
    (MulEquiv.ext fun ⟨x, y⟩ => ?_)⟩
  have hxy : ((x, y) : X × Y) = (x, 1) * (1, y) := by simp
  change ((g (x, 1)).1, (g (1, y)).2) = g (x, y)
  rw [hxy, map_mul]
  exact Prod.ext (by simp [h1]) (by simp [h2])

theorem split [Finite K] [Finite P] [Finite T] (cop : (Nat.card P).Coprime (Nat.card T)) :
    Nonempty (Next K (P × T) ≃* Next K P × Next K T) :=
  ⟨(MulEquiv.ofBijective pairN ⟨pairN_inj, pairN_surj cop⟩).symm⟩

theorem nextEmb (X Y : Type) [Group X] [Group Y] :
    ∃ f : Next K Y →* Next K (X × Y), Function.Injective f :=
  ⟨(pairN (K := K) (X := X) (Y := Y)).comp (MonoidHom.inr _ _),
    pairN_inj.comp (fun _ _ h => congrArg Prod.snd h)⟩

theorem shear_odd_pow [Finite T] (u : Shear K T) : u ^ Nat.card T = 1 :=
  MonoidHom.ext fun k => Subtype.ext (by
    rw [MonoidHom.pow_apply, SubmonoidClass.coe_pow, pow_card_eq_one']; rfl)

theorem inverted_shear_odd {m : ℕ} (ho : Odd m) (h : Group.IsNilpotent (Next K X))
    (s : MulAut X) (t : Shear K X) (hm : t ^ m = 1)
    (hi : ∀ k, s (t k) = (t k : X)⁻¹) : t = 1 := by
  have ha : action K X s t = t⁻¹ := MonoidHom.ext fun k => Subtype.ext (hi k)
  have he : (SemidirectProduct.inl t : Next K X) = 1 := by
    apply inverted ho h _ (SemidirectProduct.inr s)
    · rw [← map_pow, hm, map_one]
    · rw [← map_inv]
      apply SemidirectProduct.ext
      · simp [ha]
      · simp
  exact congrArg SemidirectProduct.left he

theorem untwist_odd [Finite K] [Finite T] (ho : Odd (Nat.card T))
    (h : Group.IsNilpotent (Next K (Next K T))) : Nonempty (Next K T ≃* MulAut T) := by
  have hz (u : Shear K T) : (SemidirectProduct.inl u : Next K T) ∈ center (Next K T) := by
    apply inverted_central ho h (flipShear K T)
    · rw [← map_pow, shear_odd_pow, map_one]
    · rw [← map_inv]
      rfl
  have hu (u : Shear K T) : u = 1 := by
    obtain ⟨b, k, hk⟩ := lift_shear u
    let t : Shear K (Next K T) :=
      (SemidirectProduct.inl.comp b).codRestrict _ (fun a => hz (b a))
    have ht : t = 1 := by
      apply inverted_shear_odd ho h (flipShear K T)
      · refine MonoidHom.ext fun a => Subtype.ext ?_
        rw [MonoidHom.pow_apply, SubmonoidClass.coe_pow]
        change (SemidirectProduct.inl (b a) : Next K T) ^ Nat.card T = 1
        rw [← map_pow, shear_odd_pow, map_one]
      · intro a
        change flipShear K T (SemidirectProduct.inl (b a)) = (SemidirectProduct.inl (b a))⁻¹
        rw [← map_inv]
        rfl
    rw [← hk]
    exact congrArg (fun z : center (Next K T) => z.val.left) (DFunLike.congr_fun ht k)
  refine ⟨MulEquiv.ofBijective SemidirectProduct.rightHom
    ⟨?_, SemidirectProduct.rightHom_surjective⟩⟩
  intro a b h
  exact SemidirectProduct.ext ((hu a.left).trans (hu b.left).symm) h

theorem next_two [Finite K] [Finite P] (hP : IsPGroup 2 P) (h : Group.IsNilpotent (Next K P)) :
    IsPGroup 2 (Next K P) := by
  have : Group.IsNilpotent (MulAut P) := Group.nilpotent_of_surjective (h := h)
    SemidirectProduct.rightHom SemidirectProduct.rightHom_surjective
  have hA : IsPGroup 2 (MulAut P) := primaryTwo hP
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  intro x
  obtain ⟨a, ha⟩ := hA x.right
  refine ⟨a + n, ?_⟩
  have hr : (x ^ 2 ^ a).right = 1 :=
    (map_pow (SemidirectProduct.rightHom : Next K P →* MulAut P) x (2 ^ a)).trans ha
  have hx : x ^ 2 ^ a = SemidirectProduct.inl (x ^ 2 ^ a).left :=
    SemidirectProduct.ext rfl (by rw [hr]; rfl)
  have hs : (x ^ 2 ^ a).left ^ 2 ^ n = 1 := MonoidHom.ext fun k => Subtype.ext (by
    rw [MonoidHom.pow_apply, SubmonoidClass.coe_pow, ← hn, pow_card_eq_one']; rfl)
  rw [pow_add, pow_mul, hx, ← map_pow, hs, map_one]

theorem decomp [Finite X] (hn : Group.IsNilpotent X) :
    ∃ (P T : Type) (_ : Group P) (_ : Group T), Finite P ∧ Finite T ∧ IsPGroup 2 P ∧
      Odd (Nat.card T) ∧ Nonempty (X ≃* P × T) := by
  classical
  let P := ∀ q : {q : Pr X // q.val = 2}, Syl X q.val.val
  let T := ∀ q : {q : Pr X // ¬ q.val = 2}, Syl X q.val.val
  let E : (∀ q : Pr X, Syl X q.val) ≃* P × T :=
    { Equiv.piEquivPiSubtypeProd (fun q : Pr X => q.val = 2) (fun q => Syl X q.val) with
      map_mul' := fun _ _ => rfl }
  have hP : IsPGroup 2 P := by
    intro x
    by_cases hne : Nonempty {q : Pr X // q.val = 2}
    · obtain ⟨i⟩ := hne
      have : Fact (Nat.Prime i.val.val) := ⟨Nat.prime_of_mem_primeFactors i.val.property⟩
      obtain ⟨k, hk⟩ := (default : Sylow i.val.val X).isPGroup' (x i)
      refine ⟨k, funext fun j => ?_⟩
      have hj : j = i := Subtype.ext (Subtype.ext (j.2.trans i.2.symm))
      have e2 : (2 : ℕ) ^ k = i.val.val ^ k := by rw [i.2]
      rw [hj, Pi.pow_apply, Pi.one_apply, e2]
      exact hk
    · exact ⟨0, funext fun j => (hne ⟨j⟩).elim⟩
  have hT : Odd (Nat.card T) := by
    rw [← Nat.coprime_two_left, Nat.card_pi]
    apply Nat.coprime_prod_right_iff.mpr
    intro j _
    have hp := Nat.prime_of_mem_primeFactors j.val.property
    have : Fact (Nat.Prime j.val.val) := ⟨hp⟩
    obtain ⟨k, hk⟩ := (default : Sylow j.val.val X).isPGroup'.exists_card_eq
    have hk' : Nat.card (Syl X j.val.val) = j.val.val ^ k := hk
    rw [hk']
    exact Nat.Coprime.pow_right k ((Nat.coprime_primes Nat.prime_two hp).mpr (fun h => j.2 h.symm))
  obtain ⟨s⟩ := sylPi X
  exact ⟨P, T, inferInstance, inferInstance, inferInstance, inferInstance, hP, hT,
    ⟨s.symm.trans E⟩⟩

theorem nil_case' (hn : Group.IsNilpotent X) (hc : OnCycle X) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ p ∣ Nat.card X ∧ OnCycle H ∧
      IsPGroup p H := by
  classical
  have : Finite X := hc.1
  obtain ⟨n, hn', ⟨r⟩⟩ := hc.2.2
  obtain ⟨⟨s⟩, h⟩ := piTower hc hn n
  obtain ⟨e⟩ := sylPi X
  have vary : ∃ p : Pr X, IsEmpty (MulAut (Syl X p) ≃* (Syl X p)) := by
    by_contra! hv
    obtain ⟨a⟩ := sylAutPi X
    exact hc.2.1.false ((a.symm.trans (MulEquiv.piCongrRight fun p => (hv p).some)).trans e)
  obtain ⟨p, hp⟩ := vary
  refine ⟨p, Syl X p, inferInstance, Nat.prime_of_mem_primeFactors p.property,
    Nat.dvd_of_mem_primeFactors p.property,
    ⟨inferInstance, hp, n, hn', ?_⟩, (default : Sylow p X).isPGroup'⟩
  apply extract (X := fun i : Pr X => Level (Syl X i) n)
    (Y := fun i : Pr X => ↥(Syl X i)) _ ((s.trans r).trans e.symm) p
  intro i j hij
  have : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  have : Fact j.val.Prime := ⟨Nat.prime_of_mem_primeFactors j.property⟩
  have : Finite (Level (Syl X i) n) := level_finite _
  exact pCop (fun eq => hij (Subtype.ext eq)) (h i).1 (default : Sylow j X).isPGroup'
