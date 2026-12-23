/-! Lnd3b §3. Intrinsic scores avoid choosing a common base and untwisting. -/

omit [Finite X] [Finite Y] in
theorem twoIso {p : ℕ} (e : X ≃* Y) (h : Two p X) : Two p Y := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f.comp e.symm.toMonoidHom,hf.comp e.symm.surjective⟩

theorem twoLow {p : ℕ} [Fact p.Prime] (h : Two p X) : Two p (P X) := by
  obtain ⟨f,hf⟩ := h
  have hn : Group.IsNilpotent (C p × C p) := by
    refine ⟨1,?_⟩
    rw [Subgroup.upperCentralSeries_one,center_eq_top_iff]
    infer_instance
  have hk : D X ≤ f.ker := (Subgroup.map_eq_bot_iff _).mp
    ((dMap f hf).trans ((dNil _).mp hn))
  exact ⟨QuotientGroup.lift (D X) f hk,QuotientGroup.lift_surjective_of_surjective _ f hf hk⟩

open Classical in
def score (p : ℕ) (X : Type) [Group X] [Finite X] :=
  if Two p (Base X) then mx p (cover X) else 0

theorem scoreIso (p : ℕ) (e : X ≃* Y) : score p X = score p Y := by
  classical
  have ht : Two p (Base X) ↔ Two p (Base Y) :=
    ⟨twoIso (baseIso e),twoIso (baseIso e).symm⟩
  have hm : mx p (cover X) = mx p (cover Y) :=
    le_antisymm (mx_rel (cover_iso e)) (mx_rel (cover_iso e.symm))
  simp only [score,ht,hm]

theorem scoreInc {p : ℕ} [hp : Fact p.Prime] (hc : OnCycle X) :
    score p X ≤ score p (MulAut X) := by
  classical
  obtain ⟨e,_⟩ := edge hc
  by_cases ht : Two p (Base X)
  · rw [score,score,if_pos ht,if_pos (twoIso e ht)]
    obtain ⟨f,hf⟩ := twoLow ht
    exact (mx_succ_le hp.out hf (cover X)).trans (mx_rel (cover_edge hc))
  rw [score,if_neg ht]
  exact Nat.zero_le _

theorem centerWitness (hc : OnCycle X) (p : ℕ) [Fact p.Prime] (hd : p ∣ Nat.card (center X)) :
    ∃ v : P X, v ∈ (proj X).ker ⊓ center (P X) ∧ v ≠ 1 ∧ v ^ p = 1 := by
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hd
  obtain ⟨hpow,hne⟩ := orderOf_eq_prime_iff.mp hz
  have hq : q X z = 1 := qone.mpr ((highest X).choose_spec 1
    (by rw [Subgroup.upperCentralSeries_one]; exact z.property))
  refine ⟨low X z,⟨MonoidHom.mem_ker.mpr ?_,mem_center_iff.mpr ?_⟩,?_,?_⟩
  · rw [proj_low,hq,map_one]
  · intro t
    obtain ⟨x,rfl⟩ := low_surj X t
    rw [← map_mul,← map_mul,mem_center_iff.mp z.property x]
  · intro h
    exact hne (Subtype.ext (joint hc (hq.trans (map_one _).symm) (h.trans (map_one _).symm)))
  · rw [← map_pow,show (z : X) ^ p = 1 from congrArg (center X).subtype hpow,map_one]

theorem noTwo (hc : OnCycle X) (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card (center X)) :
    ¬ Two p (Base X) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro ht
  obtain ⟨e,_⟩ := edge hc
  have he := locked (score p) (scoreIso p) (scoreInc (p := p)) hc
  rw [score,score,if_pos ht,if_pos (twoIso e ht)] at he
  obtain ⟨f,hf⟩ := twoLow ht
  have hlt := mx_succ_lt hp hf (cover X) (centerWitness hc p hd)
  exact (hlt.trans_le (mx_rel (cover_edge hc))).ne he
