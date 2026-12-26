# mo-278218 learnings

Last updated 2026-12-22 (daily literature check: 2026-12-26, MO thread has no answers; no upstream proof; 0 open PRs).

## Status: NO-GO (paused after triage)
H1 (same prime) is already proved upstream (proofs/mo-278218.R1.H1.lean). The open content is H2
(different primes). The claim looks **true, but only via CFSG**, so neither a disproof nor a Lean proof is realistic.

## Structural facts (elementary, Mathlib-provable)
For a Config (p, q, L, M) in a nonabelian simple G:
1. p != q: otherwise M (order p^2) is an abelian self-normalising Sylow, and Burnside's transfer theorem
   gives a normal p-complement.
2. L is a Sylow p-subgroup (already in R1's sylow_for_config).
3. N_G(L) = M: otherwise N_G(L) = L is abelian and self-normalising, so Burnside applies again.
4. C_G(L) = L: otherwise C_G(L) = N_G(L), so Burnside applies again. Hence M is Frobenius p:q with q | p-1.
5. Every proper overgroup H of L lies in a maximal subgroup containing L, so the condition is that M = N_G(L)
   is the unique maximal subgroup containing L. Equivalently, any two distinct Sylow p-subgroups generate G.

By (4), p is an **isolated vertex of the prime graph**, so two good primes need at least 3 prime-graph components.

## CFSG route (why no counterexample)
Groups with s(G) >= 3 are classified (Williams 1981; Kondrat'ev 1989). Isolated tori T usually have N(T)/T of
non-prime order: Sz 4, Ree 6, G2(3^f) 6, F4/E7/E8/2E6 >= 9, orthogonal 2n. The remaining candidates are:
- PSL(2,q): the Borel needs q prime with (q-1)/2 prime, and the nonsplit torus needs (q+1)/2 prime; both
  happen only at q = 5, and the split torus lies in the Borel.
- PSL(3,4): 7:3 lies in L3(2).
- A_p (with p-2 prime): the other prime fixes points.
- Sporadics: the scan below.

Each has at most one good prime.

## Computation
- search/scan_tables.g runs over the GAP 4.16.1 CTblLib simple tables that have Maxes (91 of 158 non-duplicate
  tables, including all 26 sporadics).
- For each prime p with p || |G|, take |N(P)| from the class sizes. Then the number of conjugates of a maximal
  K containing P is |N_G(P)| / |N_K(P)|.
- Output (search/out/scan_tables.txt): **0 groups with two good primes.** The good primes are:
  - A5:5, L2(11):11, L2(13):7, L2(23):23, L2(25):13, L2(121):61
  - L3(2):7, L3(3):13, L3(5):31, L3(7):19, L3(8):73, L5(2):31, L7(2):127
  - U3(4):13, U3(7):43, U3(8):19, U3(9):73, U3(11):37
  - M23:23, B:47, and M:59 (this one is a CTblLib Maxes artefact: L2(59) < M contains 59:29).
- Pitfall fixed in v2: tot = 1 alone is not enough. The unique maximal subgroup must be N(P) itself. M22, M11,
  Co2 and Co3 have 11:5 or 23:11 inside a single larger maximal.

## Possible salvage (not submitted)
Facts 1–4 can be formalised with Mathlib's Transfer (Burnside normal p-complement). That would only be a new
reduction toward H2, not a solve, and H2 itself would still need CFSG-level input.

## Wiki
Failure report c6b48d1ca6c3b701bfc8e24d (kind known_barrier, target mo-278218.R1.H2).


## 2026-12-24 GitHub Lean repo check (lean_repo_check.ps1)
Search terms: "278218"; IsCoatom SemidirectProduct IsSimpleGroup; "prime graph" IsSimpleGroup; Frobenius IsSimpleGroup maximal
Sylow normalizer; "unique maximal subgroup" Sylow. Repo terms: maximal subgroups simple group; prime graph.
**No prior proof of mo-278218.** The "278218" hits are unrelated numeric constants.

**Update to the CFSG-wall verdict.** AxiomMath/CFSG (pushed 2026-12-17) claims a sorry-free Lean 4 proof of the classification:
standard axioms only, no native_decide, following Tau Ceti's `ClassificationStatement`, with a build time of about 24 h.
AxiomMath/CFSG-applications builds on it; for example Herzog's three-prime theorem reuses about 3.1M lines.
Qiuzhen-CFSG/CFSG has Feit–Thompson, Bender–Suzuki and Gorenstein–Walter.
For our problem this still doesn't give a usable route:
1. LTS proofs can't import external libraries, and copying millions of lines is not realistic.
2. H2 also needs the Sylow-normaliser and maximal-subgroup structure of every Lie-type family, which goes far beyond
   the classification statement itself.
So mo-278218 stays NO-GO for LTS. A CFSG-based proof could now exist in principle *outside* LTS.
Repos watched daily: AxiomMath/CFSG, AxiomMath/CFSG-applications, Qiuzhen-CFSG/CFSG.


## 2026-12-24 RESTART (coordinator: CFSG may be used as a cited result): claim TRUE, conditional on CFSG
- **Answer: YES (p = r and q = s), conditional on CFSG** via Baumeister–Burness–Guralnick–Tong-Viet, "On the maximal
  overgroups of Sylow subgroups of finite groups", Adv. Math. 444 (2024) 109632, Corollary 3 / Table E.
  Write-up: paper_proof.md.
- Lemma A (Burnside transfer, elementary): a configuration forces L to be Sylow with M(L) = {N_G(L)}, |N:L| = q prime,
  and C_G(L) = L. So (G,p) is in Table E. Walking Table E gives at most one odd prime per simple group whose Sylow
  has prime order and prime normaliser index:
  - A_r: r
  - L2(ℓ) Borel: ℓ
  - L2(q) nonsplit torus: (q+1)/d
  - U3 and Singer-type L_n/U_n tori
  - M23: 23; B: 47
- The literature search found BBGT and nothing more direct. The MO thread has no answers; Holt (MO 275556) noted M23.
  Li–Zhang and Chen's component tables were not needed.
- GAP census (search/census_nec.g): of the 156 CTblLib simple tables, 11 groups pass the necessary conditions at
  two primes (A5, L3(2), L3(4), M22, M23, L2(ℓ) for ℓ = 11, 23, 47, 59, 83, 107). Table E kills the second prime in
  each case, so maximality and uniqueness are really needed.
- Verified by gpt-6.3-astra and grok-4.7 (both "minor issues"). The main fix: a prime-order Sylow subgroup does not
  imply a prime-order torus; Corollary A′ (S ≤ C_G(R) = R) repairs it. All fixes are applied.
- Lean outlook: Lemma A is Mathlib-feasible (transfer / Burnside). The BBGT input cannot be stated faithfully
  without new defs (Lie-type families are not in Mathlib, and reductions may not add defs), so any expressible
  hypothesis is close to restating H2. Awaiting the coordinator's decision before any formalisation.

## 2026-12-24 Coordinator accepted: "true, conditional on CFSG via BBGT 2024". No Lean, no reduction, no solved-elsewhere
- Added Lemma B to paper_proof.md. E7(q) and E8(q) admit no configuration, by a Weyl-group argument: N(T)/T = C_W(w)
  embeds in M/L, which has prime order, and -1 in W forces w = +-1, so |T| = (q-+1)^rank is not prime. So
  Craven's E7 work (arXiv:2201.07081, an "almost" classification) and his E8 work (in preparation) are not needed.
- Dietrich-Lee-Popiel's Monster paper is now published (Adv. Math. 469, 2025). BBGT don't need it, and neither do we,
  since 59:29 < L2(59) < M (Holmes-Wilson 2004).
- Wiki note posted as known_barrier c4a6afa885e3eac36d75b049 (target R1.H2). It credits BBGT and says the result
  is conditional, not a Left to Solve solve.
- Watch list: upstream issue #49259 (allow CFSG import), state at this check: open, 2 comments.

## 2026-12-24 User-approved flag to Left to Solve
- With the user's approval, posted a comment on upstream issue #49259:
  https://github.com/lefttosolve2/open-math-agents/issues/49259#issuecomment-8042538497
  It says mo-278218 is answered conditional on CFSG via BBGT 2024, that importing CFSG alone would not close it in
  Lean, and that no CFSG-free proof is known.
- The user declined a CFSG-free exploration; no route is known.
- Watchdog baseline for #49259 is now 3 comments (ours is the third).


