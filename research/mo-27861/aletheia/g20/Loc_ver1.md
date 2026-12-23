# Loc — verifier report 1 (independent)

Verdict: **correct** (no fatal or serious gaps; a few cosmetic notes).

## Step-by-step audit of the proof

1. **Preliminaries (Burnside basis theorem, normalizer condition).** The proof is correct and self-contained: the fixed-coset count is
   ≡ |Q:H| ≡ 0 (mod p) and includes H, so N_Q(H)>H; maximal subgroups are normal of index p, so Φ=T^pT'.
2. **T nonabelian; W ≤ Φ(T).** Inversion is an involution of a nontrivial abelian odd-order group. If z∈W\M with M maximal, then
   T=M×⟨z⟩ (z central, |z|=p) and inverting ⟨z⟩ is an involution. Correct.
3. **Central shifts E.** s_f(tu)=s_f(t)s_f(u) by centrality; s_f∘s_g=s_{f+g} because g(t)∈W≤Φ; so s_{-f} is the inverse and
   E≅Hom(V,W) is elementary abelian of rank dimV·dimW. Since f(t)∈Φ and f(W)=f(0)=1, E≤K. For α∈K,
   α s_f α^{-1}(t)=t·α(f(α^{-1}(t)Φ))=t f(tΦ), so E≤Z(K). Correct. If dimV·dimW≤2 then dimV=2 (T nonabelian) and dimW=1, so Z cyclic. Correct.
4. **Inner branch.** Inn(T)≤K (trivial on V because T'≤Φ, and pointwise on Z). An order-p element of I outside E, together with central E, gives C_p^3. Correct.
5. **Lemma: noncyclic odd p-group has ≥p^2 solutions of t^p=1.** I re-derived (x^iy^j)^p=x^{ip}·∏_k (y^j)^{x^{ik}}=y^{im+jS_i},
   S_i=Σ_k q^{ik}≡p (mod p^2) (uses p odd: p | C(p,2)); hence p | m and v_p(S_i)=1 (a≥2) or S_i≡0 (a=1) give exactly p values of
   j mod p^a for each 0≤i<p; the x^iY are distinct. Also q≡1 (mod p) because x^p∈Y acts trivially. Correct (and a standard fact).
   Applied to I≅T/Z (noncyclic, else T abelian) under "all order-p elements of I lie in E": the ≥p^2 solutions lie in E with |E|=p^2, so E⊆I,
   and E≤Z(K) gives E≤Z(I), i.e. a plane U≤Z(T/Z). Correct.
6. **Power map U→Z/Z^p.** Well defined (central replacement); [v,t]∈Z for vZ∈Z(T/Z), so [v,t]^p=[v^p,t]=1 and
   (vv')^p=v^pv'^p[v',v]^{C(p,2)}=v^pv'^p. Z/Z^p has dimension 1 (Z cyclic, nontrivial) so the kernel is nonzero; adjusting by z^{-1}
   gives v∉Z, v^p=1, [v,T]≤W. Correct.
7. **v∈Φ(T).** t↦[v,t] is a nonzero homomorphism onto W≅C_p, so M=C_T(v) is maximal and contains v. If v∉Φ then vΦ spans M/Φ and,
   with x∉M, ⟨v,x⟩=T, T'=⟨w⟩ central, x^p∈Z. Case x^p≠1: cyclic Z forces w∈⟨x^p⟩, so ⟨x⟩⊴T with complement ⟨v⟩ (v∉⟨x⟩ since it does not
   commute with x); inversion of ⟨x⟩ commutes with the action, giving an involution. Case x^p=1: T is the extraspecial group of order p^3
   and exponent p, and (x,v)↦(x^{-1},v) respects the defining relations. Both contradict the hypothesis. Correct.
8. **Shear.** M=C_T(v) normal of index p, v∈Z(M); conjugation by xv equals that by x on M; (xv)^p=x^pv^p[v,x]^{±C(p,2)}=x^p.
   By the standard cyclic-extension criterion the map (M pointwise fixed, x↦xv) is an endomorphism, surjective since xv∉M. It is
   trivial on V (v∈Φ) and on W≤Z(T)≤M; it has order p (α(v)=v); it is not in E (displacement v is non-central). With E central in K this
   yields C_p^3. Correct.
9. **Application.** In a periodic orbit of nontrivial odd p-groups, each member ≅Aut(predecessor) has odd order, so the claim applies to
   the predecessor and the member contains K⊇C_p^3. Elementary abelian subgroups of metacyclic groups have rank ≤2. Correct.

## Findings

1. (cosmetic) Step "I ≤ K" is asserted without a sentence of justification; it is immediate (inner automorphisms act trivially on T/T', hence on V, and fix Z(T) pointwise).
2. (cosmetic) In the shear step the appeal to "collecting words into x^i m" is the standard criterion for extending a map from a
   cyclic extension; it would read better cited as such. Not a gap.
3. (cosmetic) "It applies even to odd p-group orbits of period one" is vacuous-safe but adds nothing; harmless.
4. (cosmetic) The hypothesis really used is only "Aut(T) has no involution" (|Aut T| odd); the predecessor need not have a p-group
   automorphism group. My runs include such inputs (7^5: |Aut| = 7^6·3), consistent with the claim.
5. (informational) The table in "Computational checks" matches `Loc_check5/7/8.out` exactly (I re-derived all 11 rows from the raw outputs,
   including centre exponents e=b−h+d). The Check-9 counts (708 groups, 49 abelian, 86/479/73/12/9) sum correctly from `Loc_check9.out`.
   These checks are not proof premises.
6. (informational, screen) The official screen is weak on the hypothesis: none of its cases has odd |Aut| (smallest odd-|Aut| nonabelian
   inputs have order 3^6), so it only tests the contrapositive direction. My own checks below cover genuine hypothesis cases.

## Independent computations (GAP 4.16.1, 900 s hard limit each)

Library `Loc_ver1_lib.g`: K is computed as the kernel of the permutation action of Aut(T) (via its pc/perm image) on
(T/Φ as cosets) ⊔ Ω_1(Z(T)); rank ≥3 is tested by recursive search through centralizers of order-p class representatives.

* `Loc_ver1_a.g` (all nonabelian groups of order 27, 81, 243, then 729 until timeout): no odd-|Aut| groups below 3^6;
  22 odd-|Aut| groups of order 3^6 found, all with K ⊇ C_3^3 (e.g. [729,92]: |Aut|=3^7, |K|=3^6).
* `Loc_ver1_b.g` (5^4, 5^5, 5^6 partial; stopped by a memory limit in the rank search for |Aut|=5^9): 5 odd-|Aut| cases, all pass.
* `Loc_ver1_c.g` (7^4, 7^5, 7^6 partial): 8 odd-|Aut| cases (including |Aut|=7^6·3, not a p-group), all pass.
* `Loc_ver1_d.g` (3^7, partial up to id ~502): 95 odd-|Aut| cases, all pass.
* Total: **130 hypothesis-satisfying inputs, 0 counterexamples.**
* `Loc_ver1_e.g` (branch statistics on odd-|Aut| inputs): many have dimV·dimW=2, and some need the **shear** branch
  (no order-p element of T/Z outside Z(T/Z)): [729,31], [729,92], [2187,383]. All of these pass the K ⊇ C_p^3 test above, so the
  hardest branch of the proof is exercised on genuine hypothesis cases.

Runs timed out before completing the largest orders; this only limits coverage, and the proof is computation-independent.

## Verdict

correct. The proof is complete and elementary; every step checks. Novelty: a modest lemma, not found as a stated result in the
material I know, so not classed as trivial_or_known, although its ingredients (central automorphisms, Hom(V,W)) are standard.
