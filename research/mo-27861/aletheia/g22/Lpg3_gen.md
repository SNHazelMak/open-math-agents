# Lpg3 (round 22, GENERATOR, obstruct): the p-rank potential on p-group Aut orbits, for all primes including p = 2

Status: **partial**. Parts (A)–(D) are fully proved. They do *not* close L_two/L_odd. They show that the p-rank a_i is non-decreasing along any periodic p-group Aut orbit, except at members in an explicit "drop locus" Δ, and that it strictly increases at "strict" members. So a nonconstant orbit must pass through Δ, or must consist entirely of non-strict members of constant rank.

## Notation

- P is a finite nontrivial p-group.
- a(P) is the p-rank: the maximum k such that P has an elementary abelian subgroup of order p^k.
- S = Ω₁(Z(P)) and r = log_p|S|, so r ≥ 1.
- Φ = Φ(P) and V = P/Φ, with d = dim V = d(P).
- s = dim(SΦ/Φ).
- For an elementary abelian M ≤ P with |M| = p^{a(P)} (a *maximum* M), t(M) = dim(MΦ/Φ).

## Claim

**(A) (any finite p-group, any prime).** For every maximum elementary abelian subgroup M of P,

  a(Aut P) ≥ a(P) + (t(M) − s − 1)·r  and  a(Aut P) ≥ (d − s)·r.

**(B)** If Aut P is a p-group, then s = 0 when p is odd, and s ≤ 1 when p = 2.

**(C) (drop locus).** Suppose a(Aut P) < a(P). Then:
- every maximum elementary abelian subgroup of P is contained in Ω₁(Z(P))Φ(P), so t(M) ≤ s; and
- a(P) ≥ (d − s)r + 1.

If, in addition, Aut P is a p-group and P has nilpotency class ≤ 2, then Z(P) is cyclic (r = 1).

**(D) (orbit statement; "if … then False").** Let P_0, P_1, …, P_n ≅ P_0 be finite nontrivial p-groups with P_{i+1} ≅ Aut(P_i), where n ≥ 1. Let Δ be the set of finite p-groups Q with all three of the following properties:
- every maximum elementary abelian subgroup of Q lies in Ω₁(Z(Q))Φ(Q);
- a(Q) > (d(Q) − s(Q))·r(Q);
- Q has class ≥ 3 or cyclic centre.

Call P_i *strict* if either some maximum M has t(M) ≥ s + 2, or (d − s)r > a.

Then a(P_{i+1}) ≥ a(P_i) for every P_i ∉ Δ, and a(P_{i+1}) > a(P_i) for every strict P_i. Consequently:

> **If no P_i lies in Δ and some P_i is strict, then False.**

Equivalently, along an orbit that avoids Δ, the rank a_i is constant and every member has t(M) ≤ s + 1 for all maximum M, and a ≥ (d − s)r.

## Proof

**(A).** Let M be a maximum elementary abelian subgroup.

*S lies in M, and M ∩ Z(P) = S.* MS is elementary abelian, since S is central of exponent p, and |MS| ≥ |M|. By maximality S ≤ M. Also M ∩ Z(P) is an elementary abelian central subgroup, hence lies in S. So M ∩ Z(P) = S.

*The inner part I.* Let I = {c_m : m ∈ M} ≤ Inn(P), where c_m(x) = m x m⁻¹. Then I ≅ M/(M ∩ Z(P)) = M/S is elementary abelian of dimension a − r.

*The central shifts E′.* Let

  F = {f ∈ Hom(V, S) : f(SΦ/Φ) = 0} ≅ Hom(V/(SΦ/Φ), S),

an F_p-space of dimension (d − s)r. For f ∈ F define σ_f(x) = x·f(xΦ).
- σ_f is a homomorphism: f(xΦ) is central, so σ_f(xy) = xy f(xΦ) f(yΦ) = x f(xΦ) · y f(yΦ).
- σ_f is injective: if x f(xΦ) = 1, then x ∈ S ⊆ SΦ, so f(xΦ) = 1 and x = 1. Since P is finite, σ_f ∈ Aut P.
- Composition: σ_f σ_g(x) = x g(xΦ) f(x g(xΦ) Φ) = x g(xΦ) f(xΦ), because g(xΦ) ∈ S maps into SΦ/Φ = ker f. So σ_f σ_g = σ_{f+g}.
- σ_f = id only if f = 0.

Hence E′ = {σ_f : f ∈ F} is elementary abelian of dimension (d − s)r. This already proves the second inequality of (A).

*I and E′ commute.* σ_f c_m σ_f⁻¹ = c_{σ_f(m)} = c_{m f(mΦ)} = c_m, since f(mΦ) is central. So IE′ is elementary abelian, and

  dim IE′ = (a − r) + (d − s)r − dim(I ∩ E′).

*Bounding the intersection.* If c_m = σ_f, then for x ∈ M we have f(xΦ) = x⁻¹ m x m⁻¹ = 1, because M is abelian. So f vanishes on U = MΦ/Φ. Since S ≤ M, U ⊇ SΦ/Φ, and therefore

  I ∩ E′ ⊆ {σ_f : f|_U = 0} ≅ Hom(V/U, S),

which has dimension (d − t)r. Hence

  a(Aut P) ≥ dim IE′ ≥ a − r + (d − s)r − (d − t)r = a + (t − s − 1)r.

**(B).** Suppose s ≥ 1, and pick z ∈ S ∖ Φ. Since Φ is the intersection of the maximal subgroups, some maximal H has z ∉ H. Then P = H⟨z⟩, H ∩ ⟨z⟩ = 1 (because |z| = p), and z is central. So P = H × ⟨z⟩.
- For p odd, the map that is the identity on H and sends z ↦ z⁻¹ is an automorphism of order 2. So Aut P is not a p-group.
- For p = 2 with s ≥ 2, pick z₁, z₂ ∈ S whose images in V are independent. Let W ≤ V be a complement to their span, and let K ⊇ Φ be its preimage, of index 4. The group ⟨z₁, z₂⟩ ≅ C₂² maps injectively to V with image meeting W trivially, so K ∩ ⟨z₁, z₂⟩ = 1. Both are normal (z_i central), and |K|·4 = |P|, so P = K × C₂². The factor C₂² has an automorphism of order 3 (GL(2,2) ≅ S₃), so Aut P is not a 2-group.

**(C).** Suppose a(Aut P) < a. By (A), for every maximum M we have (t − s − 1)r < 0, so t ≤ s. Since SΦ ⊆ MΦ (as S ≤ M), it follows that MΦ = SΦ, i.e. M ≤ SΦ. Again by (A), (d − s)r < a.

Now let class(P) ≤ 2, let Aut P be a p-group, and suppose r ≥ 2. We derive a contradiction.

*Class ≤ 2 gives a ≤ d + r.* Since M/S ≅ MZ/Z, it is an elementary abelian subgroup of the abelian group P/Z, which is d-generated. The p-rank of a d-generated abelian group is at most d, so a − r ≤ d.

*P is noncyclic, so d ≥ 2.* Indeed r ≥ 2 forces P noncyclic.

*Case s = 0.* (A) gives a(Aut P) ≥ dr. Since d, r ≥ 2, dr − d − r = (d − 1)(r − 1) − 1 ≥ 0. So a(Aut P) ≥ d + r ≥ a.

*Case s = 1.* By (B) this case only occurs for p = 2, and the proof of (B) gives P = H × ⟨z⟩. Then:
- d = d_H + 1, r = r_H + 1, a = a_H + 1, and H has class ≤ 2, so a_H ≤ d_H + r_H.
- If d_H ≥ 2 (and r_H ≥ 1, since H ≠ 1 because P is noncyclic), then (A) gives a(Aut P) ≥ (d − 1)r = d_H(r_H + 1) ≥ d_H + r_H + 1 ≥ a. The middle inequality holds because d_H r_H − r_H − 1 = (d_H − 1)r_H − 1 ≥ 0.
- If d_H = 1, then P = C_{2^k} × C₂ with a = 2, and a(Aut P) ≥ (d − s)r = 1·2 = 2.

Both cases contradict a(Aut P) < a. So r = 1. ∎(C)

**(D).** Each P_{i+1} ≅ Aut P_i is a p-group, so (B) and (C) apply to every P_i.
- If P_i ∉ Δ, then by (C) (contrapositive) a(P_{i+1}) = a(Aut P_i) ≥ a(P_i).
- If P_i is strict, then (A) gives a(Aut P_i) ≥ a_i + r ≥ a_i + 1 (from t ≥ s + 2), or a(Aut P_i) ≥ (d − s)r ≥ a_i + 1.
- Along the cycle, Σ_{i=0}^{n−1}(a_{i+1} − a_i) = a_n − a_0 = 0, since P_n ≅ P_0.

If no member lies in Δ, every term is ≥ 0, so every term is 0. A strict member would contribute a term ≥ 1, which is a contradiction. The equivalent form follows from the same computation. ∎

**Sanity checks against known cases.**
- D₈ (Aut D₈ ≅ D₈) has a = 2, d = 2, r = 1, s = 0. Its maximum Klein four-groups have t = 1, and (d − s)r = 2 = a. So D₈ is neither strict nor in Δ, consistent with a constant orbit.
- C₂ → 1 is a rank drop, but Aut(1) = 1, so it lies on no periodic orbit of nontrivial groups. All orbit members here are nontrivial.

**Lean shape.**

```
theorem Lpg3 (p : ℕ) [Fact p.Prime] (P : ℕ → Type) [∀ i, Group (P i)] [∀ i, Fintype (P i)]
  (hp : ∀ i, IsPGroup p (P i)) (hnt : ∀ i, Nontrivial (P i))
  (hstep : ∀ i, P (i+1) ≃* MulAut (P i)) (n : ℕ) (hn : 1 ≤ n) (hper : P n ≃* P 0)
  (hΔ : ∀ i < n, ¬ InDropLocus (P i)) (hstrict : ∃ i < n, Strict (P i)) : False
```

Here `InDropLocus` and `Strict` are the conditions defined in (D).

## Computational checks (actually run)

**Scripts** (all in this folder):
- `Lpg3_lib.g` reads `../screenlib.g` (AutSucc, SafeId) and `Lpg3_ids.g`. It defines:
  - `MaxElAb`, which lists representatives of maximum elementary abelian subgroups via `LatticeByCyclicExtension(G, IsElementaryAbelian)`;
  - `Lpg3Data`, which computes p, a, d, r, s, t = max_M t(M), and the class;
  - `PRankExact`.
- `Lpg3Data` **explicitly builds** B = ⟨E′, Inn(M)⟩ as a group of automorphisms. It verifies that B is elementary abelian and that dim B ≥ max(a + (t − s − 1)r, (d − s)r), which checks the construction in (A). It also checks a ≤ d + r for class ≤ 2, the bound used in (C).
- `Lpg3_run.g` prints a CASE line per group and a TOTAL line. In exact mode it also computes a(Aut P) exactly, via AutSucc followed by PRankExact.
- `Lpg3_ids.g` lists the SmallGroup ids whose Aut is a p-group, taken from `search/out/ag_*.txt`. Cyclic groups are excluded.

All runs used `timeout -s KILL 900 … gap -q -b -o 8g`. The order-128 runs used `timeout 1500` and finished well inside it. Every run passed `ScreenSelfTest()`.

| run | order | groups (Aut a p-group) | construction ok | strict | in drop locus | exact a(Aut P) computed | actual drops |
|---|---|---|---|---|---|---|---|
| check1 | 8 | 2 | 2 | 0 | 0 | 2 | 0 |
| check1 | 16 | 8 | 8 | 4 | 0 | 8 | 0 |
| check1 | 32 | 35 | 35 | 26 | 0 | 35 | 0 |
| check1 | 64 | 210 | 210 | 178 | 4 | (check3) | — |
| check1 | 729 | 28 | 28 | 23 | 4 | (check3) | — |
| check2_{0,1,2} | 128 | 2066 (688+689+689) | 2066 | 1905 | 17 | (check4) | — |
| check3 | 64 drop-locus: [64,18],[64,25],[64,33],[64,35] | 4 | 4 | – | – | 4: a = 3, a(Aut) = 5 each | **0** |
| check3 | 729 drop-locus: [729,31],[729,46],[729,69],[729,90] | 4 | – | – | – | 2 of 4: a(Aut) = 5, 6 | **0** |
| check4 | 128 drop-locus (17 ids) | 17 | – | – | – | 13 of 17: a(Aut) ∈ {5, 6} | **0** |

**Detailed results.**
- No FAIL or EXACTFAIL line occurred in any output.
- Orders 27, 81 and 243 contain no noncyclic group with p-group Aut, so there is nothing to test there.
- All 25 drop-locus groups found have r = 1 (cyclic centre), d = 2 and s = 0, matching (C). Their classes are 2 (only [64,18]) or 3–5.
- [64,18] is class 2 with cyclic centre, which (C) allows.
- check3 results: the four order-64 drop-locus groups all have a(Aut P) = 5 > a(P) = 3, so no actual rank drop. [729,31] has a = 3 and a(Aut P) = 5 (|Aut| = 3^9).
- check3 at order 729 (partial at the 60-minute budget): [729,46] has a = 3 and a(Aut P) = 6. [729,69] and [729,90] were not finished.
- check4 at order 128 (partial at the budget): 13 of the 17 ids finished, namely 59, 74, 110, 116, 146, 60, 72, 117, 120, 123, 141, 144 and 121. Each has a = 3, and a(Aut P) = 5, except [128,123], which has a(Aut P) = 6. Ids 124, 127, 136 and 139 were not finished.
- **Exact rank drops observed: 0 out of the 19 drop-locus groups computed exactly.** a(Aut P) was at least a(P) + 2 in every case.

**Not covered.** Order 256 (54,462 groups with 2-group Aut) was not run, because the p-rank computation over that many groups does not fit the time budget. At orders 64, 128 and 729, the exact a(Aut P) was computed only for the drop-locus groups. For all other groups, (A) itself certifies a(Aut P) ≥ a(P).

## Relevance

- This extends Lop2's elementary-rank inequality, which covered odd p only (`g21/Lop2_gen.md` §1, §4), to **p = 2** via the split parameter s. It also adds the class-≤2, noncyclic-centre non-drop lemma at p = 2.
- It turns L_two/L_odd into a descent statement in the Lnp2 template: the p-rank is a potential that never decreases outside the explicit locus Δ and strictly increases at strict members. Δ consists of groups of class ≥ 3 or with cyclic centre, whose maximum elementary abelian subgroups lie in Ω₁Z·Φ, and with a > (d − s)r.
- On every small case, the computer finds Δ small and thin: 25 groups up to order 128 and at 729, all with r = 1 and d = 2. On every Δ-member checked exactly, a(Aut P) still exceeds a(P).
- So a counterexample orbit must either repeatedly enter Δ, which needs a genuine drop of rank in a group with cyclic centre or class ≥ 3, or be a constant-rank orbit of non-strict members with t ≤ s + 1 and a ≥ (d − s)r.
- Next sharpening: prove a(Aut P) ≥ a(P) for d = 2, r = 1 drop-locus groups, using the larger automorphism group visible computationally (a(Aut) = 5 in all checked cases).
