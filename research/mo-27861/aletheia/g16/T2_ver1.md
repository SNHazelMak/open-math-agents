# T2 — Verifier report 1

**Verdict: correct.** I found no fatal or serious gaps. I checked every step of §§1–6 by hand.
I also re-ran the author's arithmetic, wrote an independent re-implementation, ran six mutants,
and ran three new GAP checks. The screener produced no files ("writer-failed"), so nothing here
relies on the screen.

## Files

| File | Content | Result |
|---|---|---|
| `T2_ver1_arith_rerun.out` | author's `T2_check_arith.g` re-run (GAP 4.16.1, 39 s) | identical table, `T2 ARITHMETIC PASS` |
| `T2_ver1_arith.py`, `T2_ver1_arith_faithful.out` | independent Python enumeration written from the §6 text. It uses crude loop ranges, so all pruning comes from the stated inequalities | identical 18 counts (5/18/46/105/209, 0/0/0/0/73, 392/714/1590) |
| `T2_ver1_mut_*.out` | the same enumeration with one ingredient dropped | see finding 9 |
| `T2_ver1_local.g`, `T2_ver1_local_upto64.out` | §2 and §3 local checks on all noncyclic groups of order 8–64 with S≠1, for B=EI and B=Syl₂(Aut P) | no failures |
| `T2_ver1_local128.g/.out` | same checks on order 128, indices ≡4 mod 9 up to 1444 (161 groups). GAP was killed at the 900 s limit after the last progress line | no failures |
| `T2_ver1_bounds.g/.out` | §5 order bounds with **truncated** exponents b_i=min(β_i,e) on all noncyclic 2-groups of order ≤128 and on every 4th group of order 256 | no failures |
| `T2_ver1_direct.g/.out` | §4 direct-factor count c ≥ d+r−2 on G=J×C_{2^k} (J nonabelian of order 8–32, \|G\|≤128): 121 tests, 7 tight | no failures |

## Findings

1. **§2, embedding of E and the kernel statement: verified.** The corrections take values in S⊂Φ, so
   composition is additive, and conjugation acts as f↦b_S f b_V^{-1}. Testing rank-one tensors
   shows that b acts trivially on E exactly when it acts trivially on V and on S, because the
   only scalar is 1.
2. **§2, m ≤ t·2^h: verified.** The kernel of E→(F₂^t)^H is H-invariant, and a p-group acting on a
   nonzero kernel would fix a nonzero vector. Locally this held for all tested pairs (P,B).
3. **§2, Z₂(B) ≤ C_B(E) under (3): verified.**
   - Case b_S≠1: u and u·b_S are distinct nonzero functionals, so the row map onto V* is surjective
     and t≥d.
   - Case b_S=1, b_V≠1: the image contains λ⊗S, so t≥s, and B-fixedness forces B to act
     trivially on S.

   Both cases contradict (3). Counter-check: in 147 non-eligible (P,B) pairs through order 64,
   and 49 more at order 128, Z₂(B)⊄C_B(E). Hypothesis (3) is therefore genuinely needed.
4. **§2, chain of indices: verified.**
   - J∩Z₂(B) ≤ Z₂(J).
   - Z₂(J)=E·Z₂(I) because E is central in J=EI.
   - E∩I ≤ Z(I), which gives J/Z₂(J)≅I/Z₂(I)≅P/Z₃(P).
   - The map f↦((b_i−1)f)_i has kernel E^B and values in (E^B)^{d(H)}, with d(H) ≤ min(h,d(B)).
   - Z₂(X) maps into Z₂(B).

   In GAP, (4) held in all eligible cases, with equality in 7 cases through order 64 and 1 at
   order 128. Together with the author's SmallGroup(64,85), this means the bound is sharp.
5. **§3, E^B ≤ W: verified.** The automorphism x↦x·j(x) is sound:
   - j kills Z[2] because b−1 ≥ e−1 ≥ a.
   - j(z) is an even power of z because |z| ≤ 2^a < 2^b.
   - The induced map on V is square-zero.

   Commuting with 1+f gives fj=jf, and jf=0 forces f to vanish on the image of Z(P)[2^a], so
   f acts trivially on M. GAP confirmed directly that E^{Aut P} fixes Z(P)[2^a] for every
   2^a < exp(P/P'), with Aut P arbitrary (the argument does not need a 2-group): 207 tests through
   order 64 and 100 at order 128.

   The deduction t ≤ d(W) ≤ r(X)−1 uses U≠1. The case s=t=2 at r(X)=3 is correct: here d(U)=1,
   whereas Hom(A,S) ⊂ U would have rank ≥2.
6. **(1), the rank-two corollary, and (5): verified.** h ≥ h₀ comes from m ≤ t2^h ≤ (r−1)2^h, and
   the max-term is monotone in t, using d(B) ≤ d(X)−1. For (5):
   - B abelian would make E=E^B of rank m ≥ 6 > r(X)−1.
   - Hence d(B)=2 and Z(B) ≤ Φ(B).
   - An element u∈U outside Φ(X) would give X=⟨u⟩B and a cyclic M.
7. **§1 and §4: verified.**
   - The rank-two facts in T1 §2 (U[2]≤X′, no direct cyclic factor, T fixes Z[2]) indeed never
     use the nonincreasing-edge hypothesis.
   - s≥2 follows.
   - (6) is exact, since T∩I≅Z₂/Z.
   - g≥1 for r=2, a=1, as in T1 (3).
   - g≥h₀ for r=2 with d=3 or k=1. In both cases Z≤Φ: for d=3 by (5); for k=1 because U=U[2]≤G′
     and a central element of Φ of order 2^e gives W≤Φ. So T acts trivially on V and S, and
     I_G·T ≤ C_B(E).
   - The direct-factor count c≥d+r−2: the two shear groups meet only modulo inners, checked by
     computation (finding 10).
   - For δ=0 and a=1, c≥r: two corrections that differ by an inner force the conjugator to have
     its B-component in Z(B), which fixes M=Z(P)[2] (T1 §1), so the inner is trivial.
8. **§5 bounds: verified analytically and by GAP.**
   - v=0: G/Z has exponent ≤2^e and x₁^{2^{b₂}} is central.
   - (8) is T1 (6) with max over h of h+Σ_{j≥h} j = 1+C(v,2).
   - (9): exp(Z₂/Z) ≤ 2^e, the class-two commutator bounds, and x₁^{2^{2b₂}}∈Z.
   - δ ≤ min(d−2, number of distinct z₂..z_r), because D has distinct cyclic orders and Z(G₀)
     contributes one 2^e.

   The GAP check (`T2_ver1_bounds`) used the truncated b_i, which is stronger than the author's
   untruncated test:

   | Bound | Order ≤128: cases (tight) | Every 4th group of order 256: cases (tight) |
   |---|---|---|
   | v=0 | 1134 (822) | 9079 (8334) |
   | (8) | 278 (15) | 981 (41) |
   | (9) | 241 (8) | 824 (10) |

9. **§6 enumeration: verified, and every cut is load-bearing.** The script matches the text:
   - The r loop has 3 extra units.
   - D₀ ≥ e+(d−1)r, and the bound on Σb.
   - The δ=dmax relaxation, with m₀=d(r−1) only when 1∈tail (the only way s<r).
   - λ=2 when (9) is below q, since class ≥4 forces G/Z₃ to be noncyclic.
   - The g₀ raise only applies when the successor row is known.
   - The cap is min(p_max, C+n−L−c₀−g₀).

   My Python version, written independently, reproduces all 18 counts. Mutant three-edge counts
   at q=21, against 0 when faithful:

   | Ingredient dropped | Three-edge count at q=21 | First survivor appears at |
   |---|---|---|
   | (1) | 27807 | q=19 |
   | λ | 395 | q=20 |
   | g-raise | 33499 | q=19 |
   | (8)/(9) caps | 8573 | q=20 |
   | c₀=r for a=1 | 5837 | q=20 |
   | v≥5 at rank two weakened to v≥4 | 0 | — |

   So the conclusion genuinely depends on each of findings 3–8, and I have checked each of those.
10. **Cosmetic.**
    - In (9), the justification "the 2^{b_j}-th power of generator j is in J′" is literally
      valid only when b_j=β_j. That is the only case in which (9) is used (b₂<e), and the bound
      also follows from exp(Z₂/Z) ≤ 2^e.
    - "#{z₂,…,z_r}" should read "number of distinct values".
    - The §6 sentence "both terms involving m in (1) are nondecreasing" is correct but terse.
11. **Scope (cosmetic).** The result relies on T1 and D1(c), both verified earlier, and on
    O2's class-two lemma. It is a necessary condition only. It does not exclude twisted orbits
    or ordinary Aut-cycles.

No counterexample was found. Verdict: **correct**.
