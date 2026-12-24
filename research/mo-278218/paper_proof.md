# mo-278218: paper proof, conditional on CFSG (via Baumeister–Burness–Guralnick–Tong-Viet 2024)

**Status:** the claim is TRUE, *conditional on CFSG*. The only non-elementary input is Corollary 3 / Table E of
B. Baumeister, T.C. Burness, R.M. Guralnick, H.P. Tong-Viet, *On the maximal overgroups of Sylow subgroups of
finite groups*, Adv. Math. 444 (2024) 109632 (author PDF: https://seis.bristol.ac.uk/~tb13602/docs/sylow_final.pdf,
dated 25 Feb 2024). Below this is called [BBGT]. Their proof uses CFSG and the known maximal-subgroup lists.

## Statement (pinned OMA.S_mo_278218.main)
Let G be a finite simple group. Suppose Config(p,q,L,M) and Config(r,s,L',M') hold. Then p = r and q = s.

Here Config(p,q,L,M) means all of the following:
- p and q are primes, and |L| = p;
- M is a maximal subgroup;
- M ≅ C_p ⋊_φ C_q for some action φ;
- L < M, and every proper subgroup H with L < H equals M.

## Lemma A (elementary; Burnside transfer)
Let G be simple and suppose Config(p,q,L,M) holds. Then:
1. G is nonabelian.
2. p ≠ q, and L is a Sylow p-subgroup.
3. N_G(L) = M, so |N_G(L)| = pq.
4. C_G(L) = L, q | p − 1, and p is odd.
5. M is the unique maximal subgroup of G containing L. In the notation of [BBGT], M(L) = {N_G(L)}.

*Proof.*
1. If G is abelian then |G| is prime. A coatom of the subgroup lattice of a group of prime order is trivial, but
   |M| = pq > 1. So G is nonabelian.
2. G is not a p-group (it is nonabelian simple), so any Sylow p-subgroup P ⊇ L is proper. By uniqueness, P = L or
   P = M. Suppose p = q. Then |M| = p², so M is abelian, and P = M (take P ⊇ M; uniqueness). Also N_G(M) = M,
   because M is maximal and not normal. Burnside's normal p-complement theorem (P ≤ Z(N_G(P))) then gives a normal
   p-complement K. Since p | |G| we have K ≠ G, so K = 1 and G = M is abelian, a contradiction. Hence p ≠ q. Then M
   is not a p-group, so P = L, i.e. L is a Sylow p-subgroup. (Same argument as `sylow_for_config` in
   reductions/mo-278218.R1.lean upstream.)
3. N_G(L) ≠ G, because L ≠ 1 and L ≠ G. If N_G(L) = L, then N_G(L) = C_G(L) = L, and Burnside gives the same
   contradiction. So L < N_G(L), and uniqueness forces N_G(L) = M.
4. We have L ≤ C_G(L) ≤ N_G(L) = M with |M : L| = q prime, so C_G(L) ∈ {L, M}. If C_G(L) = M = N_G(L), Burnside
   applies again. So C_G(L) = L, and M/L ≅ C_q embeds in Aut(C_p) ≅ C_{p−1}.
5. Any maximal subgroup K ⊇ L satisfies L < K (since K ≠ L by point 3) and K ≠ G, so K = M. ∎

**Corollary A′ (torus collapse).** If S is an abelian subgroup with L ≤ S, then S ≤ C_G(L) = L, so S = L. In
particular, whenever a Table E row says that N_G(R0) is the normaliser of a cyclic (abelian) torus S ⊇ R, we get
S = R, so the torus itself has prime order r. Independently, [N_G(R):R] = [N_G(S):S]·[S:R] whenever
N_G(R) = N_G(S), so the index is a multiple of [N_G(S):S].

## Theorem (conditional on [BBGT], hence on CFSG)
A finite simple group G has at most one prime p for which some Config(p, ·, ·, ·) holds. Hence the pinned
statement holds: once p = r, Lemma A makes L and L′ Sylow p-subgroups, so L′ = L^g for some g by Sylow conjugacy.
Then M′ = N_G(L′) = N_G(L)^g = M^g, so pq = |M| = |M′| = ps and q = s. (This is also R1.H1, proved upstream in
proofs/mo-278218.R1.H1.lean.)

*Proof.* Suppose Config(p,q,L,M) holds. Then G = T is nonabelian simple, and G/T = 1 is a p-group. By Lemma A,
L = R is a Sylow p-subgroup with M(R) = {N_G(R)} and R0 = R ∩ T = R. So by [BBGT, Corollary 3] the pair (G,p) is in
Table E (p. 48). Moreover, Lemma A also forces |R| = p, p odd, and |N_G(R) : R| = q prime.

Walk through Table E, using [BBGT] notation (q₀ = ℓ^f is the field size; r_i is a primitive prime divisor of
q₀^i − 1):
- **r = 2 rows** (L2 with types GL1≀S2 and GL1(q₀²), L3, PSp4, 2B2, 2G2 with r = 3 and Sylow of order q₀³): excluded,
  because p is odd or |R| > p.
- **A_r, r**: N = AGL1(r) ∩ A_r = r:(r−1)/2. This gives at most the single prime r = n.
- **L2(q₀), r = ℓ (the P1 row)**: R has order q₀. Prime order forces q₀ = ℓ prime, and then N = ℓ:(ℓ−1)/2.
- **L2(q₀), r = r₂ (type GL1(q₀²))**: N = D_{2m} with m = (q₀+1)/(2,q₀−1), the normaliser of the cyclic nonsplit
  torus S. By Corollary A′, S = R, so m = r and N = D_{2r} (index 2). Without A′: [N:R] = 2m/r is prime only if
  m = r. The printed conditions exclude r ≤ 5 when f ≤ 2.
- **L3(q₀), r = 3**: only G = PGL3(4), which is not simple. Excluded.
- **U3(q₀), r = ℓ**: R has order q₀³. **U3(8), r = 3**: |R| = 3⁴. Both excluded.
- **U3(q₀), r = r₆ (type GU1(q₀³))**: N = T:3 with T cyclic of order (q₀²−q₀+1)/(3,q₀+1). By Corollary A′, T = R,
  so r = |T|. This is one prime.
- **L_n(q₀), r = r_n (Singer type)**: N = T:n with T cyclic and n ≥ 3 prime (the arXiv source prints n ⩾ 3). By A′,
  r = |T|. One prime.
- **U_n(q₀), r = r_{2n}**: likewise, one prime. (U5(2) at r = 11 appears to satisfy the generic conditions
  literally, but BBGT Prop. 6.4 treats it separately and finds M(R) = {L2(11)}; in any case we only use the
  necessary direction of Corollary 3, so over-inclusion cannot create a second prime.)
- **2B2 with r₄, 2G2 with r₆, 3D4 with r₁₂, 2F4 with r₁₂, E8 with r₁₅ or r₃₀**: the torus S has
  [N_G(S):S] = 4, 6, 4, 12, 30 (the Suzuki, small Ree and large Ree values are stated in BBGT's proof of
  Corollary 4, p. 39; for 3D4 and E8 they are the orders of the twisted Coxeter element centraliser in the Weyl
  group, 4 and 30, by Springer's theory of regular elements). By A′, S = R and [N:R] is one of these numbers;
  even without A′, [N:R] is a multiple of one of them. None is prime. Excluded.
- **Sporadics**: the rows are M23 (23:11), J1 (19:6), J3 (r = 3, R not of prime order), J4 (29:28, 43:14),
  Ly (37:18, 67:22), Fi24′ (29:14) and B (47:23). Only M23 at 23 and B at 47 have |N:R| prime. Each is a single
  prime.

So for a fixed simple group, Table E has at most one row with odd r, |R| = r and |N:R| prime. There are two
exceptions to that count, both handled by arithmetic:
- In L2(q₀), the P1 row (q₀ = ℓ prime) and the r₂ row can both apply only if (ℓ−1)/2 and (ℓ+1)/2 are both prime.
  That forces ℓ = 5 and r = 3, which the r₂ row excludes (f = 1 and r = 3 ≤ 5).
- Exceptional isomorphisms [BBGT, Remarks 9.2(a), 9.3(a); KL Prop. 2.9.1]:
  - A5 ≅ L2(4) ≅ L2(5): every row gives r = 5.
  - L2(7) ≅ L3(2): every row gives r = 7. L3(2) is excluded from the tables and listed as L2(7).
  - A6 ≅ L2(9): the r₂ row gives r = 5, excluded by f = 2 and r ≤ 5.
  - A8 ≅ L4(2): n = 4 is not prime.
  - U3(3) ≅ G2(2)′: the r₆ row with r = 7 is excluded by f = 1, |R| = r and r ≤ 7.
  - L2(8) ≅ 2G2(3)′: q₀ + 1 = 9 is not prime.
  - PSp4(2)′ ≅ A6 ≅ L2(9): as above, no prime.
  - PSp4(3) ≅ U4(2): the PSp4 row has r = 2, and the unitary Singer row needs prime dimension, but 4 is composite.

  These are all the isomorphisms between the groups listed in Table E [KL, Prop. 2.9.1].

Hence two configurations at different primes p ≠ r cannot coexist (this is R1.H2), and the theorem follows (also
via R1.main upstream). ∎

## Cross-checks
- research/mo-278218/search/out/scan_tables.txt is the CTblLib scan of the 89 nonabelian simple tables that have Maxes (67 more have no Maxes; 156 in all). Its good primes
  coincide with the Table E rows above. The one exception is M:59, an artefact of the incomplete Monster Maxes in
  CTblLib: 59:29 < L2(59), which is maximal in M [Holmes–Wilson 2004; Dietrich–Lee–Popiel 2023], and Table E has
  no Monster row.
- research/mo-278218/search/out/census_nec.txt applies the necessary conditions (|G|_p = p, |C(x)| = p and
  |N:P| prime) to all 156 nonabelian simple tables in CTblLib (the scripts print "DONE 158", the size of the unfiltered name list).
  - Eleven groups pass at two primes: A5, L3(2), L3(4), M22, M23, and L2(ℓ) for ℓ = 11, 23, 47, 59, 83, 107.
  - In every one of them, Table E rules out the second prime:
    - L2(ℓ): the split torus lies in the Borel subgroup.
    - A5: the 3-subgroup lies in A4.
    - L3(2): S3 lies in S4.
    - L3(4): 5 lies in A5, and 7:3 lies in L3(2).
    - M22: 7:3 and 11:5 are not maximal.
    - M23: 11:5 lies in L2(11).
- The literature confirms that the MO thread (no answers) and MO 275556 (Holt: M23 refutes "only PSL2(p)") do not
  settle the question.

## What is conditional
Only [BBGT] Corollary 3 / Table E, which depends on CFSG and on maximal-subgroup classifications (Bray–Holt–
Roney-Dougal, Kleidman–Liebeck, Craven, Dietrich–Lee–Popiel, ...). Lemma A and the case walk are elementary, apart from the standard torus-normaliser indices cited above.

## Verification
Two independent adversarial reviews, by gpt-6.3-astra and grok-4.7 on 2026-12-24, both returned "minor issues"
and no counterexample. Every issue they raised has been fixed above: torus collapse (A′), index multiples,
r ≤ 5 in the L2 r₂ row, the extra isomorphisms, U5(2), the table counts, and the self-contained Sylow and
conjugacy steps.

