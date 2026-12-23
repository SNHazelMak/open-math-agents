
/-! ## Nondirect leaf: assembly

Remaining gap (single sorried helper): `NonDirect.nondirect_orbit`.
Everything else in this leaf is proved: the Lnd3b one-step growth `NonDirect.grow`, the local
strictness `NonDirect.step`, transport of admissible subgroups along twisted isomorphisms of covers
`NonDirect.admissible_rel`, and the periodicity contradiction `NonDirect.periodic_false`. -/

namespace NonDirect

/-- The data produced by S1 §1 (2)–(4) + N1f for a non-nilpotent, nondirect cycle member:
a finite group `Q`, a prime `p` with `Q ↠ C_p × C_p`, a sequence of finite covers
`c i : P_i ↠ Q` with `P_{i+1} ≅ T_Q(P_i)` over `Q` up to a twist, returning after `ℓ ≥ 1` steps,
whose initial kernel contains a nontrivial central element of order `p`. -/
structure Orbit where
  Q : Type
  [grp : Group Q]
  [fin : Finite Q]
  p : ℕ
  hp : p.Prime
  two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p)
  htwo : Function.Surjective two
  c : ℕ → Cover Q
  hrel : ∀ i, Rel (succCover (c i)) (c (i + 1))
  ℓ : ℕ
  hℓ : 1 ≤ ℓ
  hper : Rel (c ℓ) (c 0)
  hv : ∃ v : (c 0).P, v ∈ (c 0).π.ker ⊓ Subgroup.center (c 0).P ∧ v ≠ 1 ∧ v ^ p = 1

attribute [instance] Orbit.grp Orbit.fin

/-- REMAINING GAP. Informal proof (verified: S1 §1 (2)–(4) in `aletheia/g15/S1_gen.md`,
N1f (a4),(b)–(d) in `aletheia/g13/N1f_rev.md`, Lnd3b §4 in `aletheia/g22/Lnd3b_gen.md`).
Let `G = G_0, G_1 = Aut G_0, …` be the cycle through `G` (period `ℓ₀ ≥ 2`).
(1) Structure (S1 §1 (2)–(4)): `K = G/Z_∞(G)` is centreless and the same for all members,
  `Q = K/γ_∞(K)` is its largest nilpotent quotient, and there are finite nilpotent covers
  `π_i : P_i ↠ Q` with `G_i ≅ K ×_Q P_i` and `P_{i+1} ≅ T_Q(P_i) = Succ π_i` over `Q`
  (after the S1 twist removal, up to an automorphism of `Q`); `P_{i+ℓ₀} ≅ P_i` up to twist.
(2) Dichotomy (Lnd3b §4): suppose for every `i` and every prime `p` with noncyclic Sylow `Q_p`
  the Sylow `p`-subgroup of `ker π_i` is trivial. For cyclic `Q_p` the local successor is
  `Q_p × R(P_{i,p})` (all `c_q` trivial on `Q_p`), so by the product formula N1f (a4) every
  `π_i` is direct over `Q`; then every automorphism of `Q` lifts, and N1f (c)
  (`r_K⁻¹(Λ(P_i)) = Inn K`) gives `Aut K = Inn K`, i.e. `K` complete, so
  `G ≅ K × ker π_0` with nilpotent second factor: `DirectShape G K (ker π_0)`, contradicting `hnd`.
(3) Hence some `i` and prime `p` with `Q_p` noncyclic have `N_{i,p} ≠ 1`. As `P_i` is nilpotent,
  `N_{i,p} ⊓ Z(P_{i,p}) ≠ 1` by the class equation, and it is central in `P_i` (other Sylow
  factors commute); Cauchy gives `v` of order `p`. `Q_p` noncyclic gives `d_p(Q) ≥ 2`, i.e. a
  surjection `two : Q ↠ C_p × C_p` (Burnside basis theorem on the Frattini quotient).
  Reindex `c j := P_{i+j}`, `ℓ := ℓ₀`. Non-nilpotency of `G` makes `Q ≠ K` meaningful but is only
  used through (1). -/
theorem nondirect_orbit (G : Type) [Group G] (hG : OnCycle G) (hnil : ¬ Group.IsNilpotent G)
    (hnd : ∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) : Nonempty Orbit := by
  sorry

theorem Orbit.false (O : Orbit) : False :=
  periodic_false O.hp O.htwo O.c O.hrel O.hℓ O.hper O.hv

end NonDirect

theorem nondirect_false (G : Type) [Group G] (hG : OnCycle G) (hnil : ¬ Group.IsNilpotent G)
    (hnd : ∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) : False := by
  obtain ⟨O⟩ := NonDirect.nondirect_orbit G hG hnil hnd
  exact O.false
