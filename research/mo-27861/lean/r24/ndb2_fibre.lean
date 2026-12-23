/-! The two characteristic projections of S1 §1. We keep their names
intrinsic to each group and transport both across an edge. -/

abbrev P (X : Type) [Group X] [Finite X] := X ⧸ D X
abbrev Q (X : Type) [Group X] [Finite X] := P (Base X)
abbrev low (X : Type) [Group X] [Finite X] : X →* P X := QuotientGroup.mk' (D X)

theorem low_surj (X : Type) [Group X] [Finite X] : Function.Surjective (low X) :=
  QuotientGroup.mk'_surjective _

theorem low_one {x : X} : low X x = 1 ↔ x ∈ D X := QuotientGroup.eq_one_iff _

def lowIso (e : X ≃* Y) : P X ≃* P Y :=
  QuotientGroup.congr _ _ e (dMap e.toMonoidHom e.surjective)

def proj (X : Type) [Group X] [Finite X] : P X →* Q X :=
  QuotientGroup.lift (D X) ((low (Base X)).comp (q X)) fun x hx =>
    low_one.mpr (by rw [← dMap (q X) (qsurj X)]; exact ⟨x,hx,rfl⟩)

theorem proj_low (x : X) : proj X (low X x) = low (Base X) (q X x) := rfl

def cover (X : Type) [Group X] [Finite X] : Cover (Q X) where
  P := P X
  π := proj X
  surj t := by
    obtain ⟨x,hx⟩ := ((low_surj (Base X)).comp (qsurj X)) t
    exact ⟨low X x,hx⟩

theorem cover_iso (e : X ≃* Y) : Rel (cover X) (cover Y) := by
  refine ⟨lowIso e,lowIso (baseIso e),?_⟩
  intro t
  obtain ⟨x,rfl⟩ := low_surj X t
  rfl

theorem joint (hc : OnCycle X) {x y : X} (hq : q X x = q X y)
    (hl : low X x = low X y) : x = y := by
  apply div_eq_one.mp
  apply wZ hc
  · apply dW X
    apply low_one.mp
    rwa [map_div,div_eq_one]
  · apply qone.mp
    rwa [map_div,div_eq_one]

/-- S1 (2): the simultaneous projections identify X with the fibre product. -/
theorem fibre (hc : OnCycle X) (k : Base X) (t : P X) (h : low (Base X) k = proj X t) :
    ∃! x : X, q X x = k ∧ low X x = t := by
  obtain ⟨y,rfl⟩ := low_surj X t
  have hd : k / q X y ∈ (D X).map (q X) := by
    rw [dMap _ (qsurj X),← low_one,map_div,div_eq_one]
    exact h
  obtain ⟨d,hd,hdq⟩ := hd
  have hk : q X (d * y) = k := by rw [map_mul,hdq,div_mul_cancel]
  have ht : low X (d * y) = low X y := by rw [map_mul,low_one.mpr hd,one_mul]
  exact ⟨d*y,⟨hk,ht⟩,fun x hx => joint hc (hx.1.trans hk.symm) (hx.2.trans ht.symm)⟩

theorem liftPair (hc : OnCycle X) (k : Base X) (b : MulAut (P X))
    (hb : ∀ t, proj X (b t) = low (Base X) k * proj X t * (low (Base X) k)⁻¹) :
    ∃ a : MulAut X, (∀ x, q X (a x) = MulAut.conj k (q X x)) ∧
      ∀ x, low X (a x) = b (low X x) := by
  have ex (x : X) : ∃ y : X, q X y = MulAut.conj k (q X x) ∧ low X y = b (low X x) := by
    apply (fibre hc _ _ ?_).exists
    rw [hb,proj_low,MulAut.conj_apply,map_mul,map_mul,map_inv]
  choose f hf hg using ex
  let a : X →* X :=
    { toFun := f
      map_one' := joint hc (by rw [hf,map_one,map_one]) (by rw [hg,map_one,map_one])
      map_mul' := by
        intro x y
        apply joint hc
        · rw [hf,map_mul,map_mul,map_mul,hf,hf]
        · rw [hg,map_mul,map_mul,map_mul,hg,hg] }
  have hi : Function.Injective a := by
    intro x y h
    change f x = f y at h
    apply joint hc
    · apply (MulAut.conj k).injective
      rw [← hf,← hf,h]
    · apply b.injective
      rw [← hg,← hg,h]
  exact ⟨MulEquiv.ofBijective a ⟨hi,Finite.surjective_of_injective hi⟩,hf,hg⟩

def lowAction (X : Type) [Group X] [Finite X] : MulAut X →* MulAut (P X) where
  toFun a := lowIso a
  map_one' := by
    apply MulEquiv.ext
    intro t
    obtain ⟨x,rfl⟩ := low_surj X t
    rfl
  map_mul' := by
    intro a b
    apply MulEquiv.ext
    intro t
    obtain ⟨x,rfl⟩ := low_surj X t
    rfl

theorem lowAction_low (a : MulAut X) (x : X) : lowAction X a (low X x) = low X (a x) := rfl

section Motion
variable (r : MulAut X →* Base X) (hr : ∀ a x, q X (a x) = MulAut.conj (r a) (q X x))

def motion (r : MulAut X →* Base X) (hr : ∀ a x, q X (a x) = MulAut.conj (r a) (q X x)) :
    MulAut X →* Succ (proj X) :=
  (((low (Base X)).comp r).prod (lowAction X)).codRestrict _ (by
    intro a t
    obtain ⟨x,rfl⟩ := low_surj X t
    change proj X (low X (a x)) = low (Base X) (r a) * proj X (low X x) * (low (Base X) (r a))⁻¹
    rw [proj_low,hr,MulAut.conj_apply,map_mul,map_mul,map_inv,proj_low])

theorem motion_surj (hc : OnCycle X) : Function.Surjective (motion r hr) := by
  rintro ⟨⟨u,b⟩,hb⟩
  obtain ⟨k,rfl⟩ := low_surj (Base X) u
  obtain ⟨a,ha,ha'⟩ := liftPair hc k b hb
  have hk : r a = k := by
    apply baseFaithful
    apply MulEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := qsurj X z
    exact (hr a x).symm.trans (ha x)
  refine ⟨a,Subtype.ext (Prod.ext (congrArg (low (Base X)) hk) (MulEquiv.ext ?_))⟩
  intro t
  obtain ⟨x,rfl⟩ := low_surj X t
  exact ha' x

theorem motion_ker (hc : OnCycle X) (hrc : ∀ x, r (MulAut.conj x) = q X x) :
    D (MulAut X) = (motion r hr).ker := by
  have hd : D (MulAut X) = (D X).map MulAut.conj :=
    eq_of_le_of_card_ge (dRange hc) ((Nat.le_of_dvd Nat.card_pos
      ((D X).card_map_dvd _)).trans_eq (dLocked hc))
  rw [hd]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    apply Prod.ext
    · change low (Base X) (r (MulAut.conj x)) = 1
      rw [hrc,← proj_low,low_one.mpr hx,map_one]
    · apply MulEquiv.ext
      intro t
      obtain ⟨y,rfl⟩ := low_surj X t
      change low X (MulAut.conj x y) = low X y
      rw [MulAut.conj_apply,map_mul,map_mul,map_inv,low_one.mpr hx]
      simp
  · intro a ha
    have he : (low (Base X) (r a),lowAction X a) = (1,1) :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    have hm : r a ∈ (D X).map (q X) := by
      rw [dMap _ (qsurj X),← low_one]
      exact congrArg Prod.fst he
    obtain ⟨x,hx,hxa⟩ := hm
    refine ⟨x,hx,MulEquiv.ext fun y => joint hc ?_ ?_⟩
    · rw [hr,hr,hrc,hxa]
    · have h : low X (a y) = low X y :=
        DFunLike.congr_fun (show lowAction X a = 1 from congrArg Prod.snd he) (low X y)
      rw [h,MulAut.conj_apply,map_mul,map_mul,map_inv,low_one.mpr hx]
      simp

end Motion

/-- S1 (3) with change of base along the canonical hypercentral isomorphism. -/
theorem cover_edge (hc : OnCycle X) : Rel (succCover (cover X)) (cover (MulAut X)) := by
  obtain ⟨e,he⟩ := edge hc
  let r := e.symm.toMonoidHom.comp (q (MulAut X))
  have hrc (x : X) : r (MulAut.conj x) = q X x := by
    change e.symm (q _ (MulAut.conj x)) = q X x
    rw [← he,e.symm_apply_apply]
  have hr (a : MulAut X) (x : X) : q X (a x) = MulAut.conj (r a) (q X x) := by
    rw [← hrc,← conjNat,map_mul,map_mul,map_inv,hrc,MulAut.conj_apply]
  let f : P (MulAut X) ≃* Succ (proj X) :=
    QuotientGroup.liftEquiv _ (motion_surj r hr hc) (motion_ker r hr hc hrc)
  refine ⟨f.symm,lowIso e,?_⟩
  intro t
  obtain ⟨a,rfl⟩ := (f.surjective.comp (low_surj (MulAut X))) t
  change proj (MulAut X) (f.symm (f (low (MulAut X) a))) =
    low (Base (MulAut X)) (e (e.symm (q (MulAut X) a)))
  rw [f.symm_apply_apply,proj_low,e.apply_symm_apply]
