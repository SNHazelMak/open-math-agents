# P7 verification report (verifier 1)

**Claim (P7).** In a nonconstant periodic Aut-sequence of finite 2-groups, the minimum order cannot be 2^10. Combined with P3–P6, every member therefore has order ≥ 2^11.

**Verdict: correct.**
- No fatal or serious findings.
- Three cosmetic findings and one fixable presentation point are listed below.

## A. Hand-checked proof steps

### 1. §1 necessary conditions (correct)

Each of the following was checked by hand:
- Choice of edge.
- E ≥ 4, from P3's elementary-centre case.
- Webb's bounds 1 ≤ o ≤ n and m ≤ 9.
- Davitt's result n = o when m ≤ 4.
- Condition (A1).
- Inequalities (B): n+1 ≤ t0 ≤ t ≤ u+o, v+t0 ≤ 10, and n ≤ 7.
- Inequality (D), including the sub-case exp S < E ⇒ exp B = E, |Aut B| ≥ |B|/2.
- Webb's t−h ≤ o−1.
- The Frattini condition when h = u+o.
- The cyclic-tie argument: shifts into Ω1Z are central automorphisms forming a group of rank ≥ 2, which contradicts |Z(A)| ≤ |Z| when n = o.
- The displacement argument. I independently re-derived, by binomial expansion, that a central automorphism of order E has displacement onto cyclic Z.

### 2. §2, m = 9 ⇒ d ≤ 3 (correct)

Each of the following was checked:
- Z is forced to be cyclic.
- τ_b is an automorphism. This uses y² = z, which holds.
- D ≤ Φ(I), via the argument that A/Inn has order 2.
- The span of symmetric l×l matrices has dimension l(l+1)/2.
- The case h = u is impossible, since 6 > 5.
- In the case h = u+1:
  - H ≤ ∩ ker θ_b;
  - v ≥ l + l(l+1)/2, which forces d = 4, l = 2, E = 4;
  - identity (S) holds;
  - the final commutator-order contradiction follows.

### 3. §3 marked-class count (correct)

The following were checked:
- There are 2^h·R marked classes.
- |Aut P| = 2^h·Q/b.
- Q < 1024·|Hom(M,Z)|.
- The Möbius-inversion formula for R is right.

### 4. §5 orbit computation (correct)

- P5Cover is called with e' = max(E, exp M). This equals E in every row, because exp M ≤ 4 ≤ E.
- The change-of-lift action on the W-coordinates and the K-rows is right.
- The mass check Length(good) = R·2^h is a genuine cross-validation, because it compares two different cover constructions (SchurExtension and EpimorphismSchurCover).
- In all 27 rows, the DIRECT rebuilds confirm the predicted |Aut P| for the representative of the largest orbit.
- In every row, max ≤ required/2, so |Aut P| ≥ 2048 throughout.

### 5. Scan bookkeeping (correct)

- The DONE totals for m = 8 and m = 9 sum exactly to the stated table.
- The m = 9 intervals cover 1..60903 contiguously.
- The m = 8 intervals cover 1..56092 contiguously.
- The P7Cheap code matches the proof. ZList partitions are in descending order, so z[1] = E.

## B. Independent computations (files `P7_ver1_*` in g17)

### 6. Independent filter re-implementation (`P7_ver1_indep.g`)

This is a re-implementation of the filters, written independently of the author's code. It uses:
- its own enumeration of Z types and its own embedding test;
- Size(AutomorphismGroup(I)) computed directly, not taken from the census;
- AbelianInvariantsMultiplier;
- P4's EpimorphismSchurCover-based CoverData together with GoodCount.

Results:
- **m = 3,4,5,6, full range:** the VKEEP lists match the author's KEEP rows exactly. The per-filter statistics vectors match the author's DONE lines component by component. For example, m = 6 gives [256,267,0,31,84,99,35,12,6] in both.
- **m = 7, full range (1..2328):** VKEEP is exactly {2, 5, 8, 65, 75}, the same as the author's list. RESULT_M7.
- **m = 8, indices 1..1000:** VKEEP is {16, 94, 103, 192, 194, 332, 333, ...}, matching the author's 8a KEEPs. RESULT_M8.

### 7. Orbit–stabilizer mass test (`P7_ver1_mass.g`)

For every pair (I, Z) that occurs in the SmallGroups catalogue, the test checks that Σ_P |Aut I|·|Aut Z|/|Aut P| equals the R computed by P7's own SchurExtension + GoodCount path. Here P runs over the actual catalogued central extensions of type (I, Z).

| Order | Keys | Types | Mismatches |
|---|---|---|---|
| 64 | 27 | 256 | 0 |
| 128 | 88 | 2313 | 0 |
| 256 (with Z ≥ 8) | — | — | not finished; killed at the 900 s limit, no result |

This validates the counting identity that underlies §3 and §5 against brute force.

### 8. Census and rank-ordering spot checks (`P7_ver1_spot.g`)

- **Census:** I took 40 random nonabelian groups of order 128 and 25 of order 256 and computed Size(AutomorphismGroup) directly. All 65 agree with column 4 of the census (0 bad).
- **Rank ordering in SmallGroups(512):**
  - 150 random indices > 60903 all have rank ≥ 4.
  - 100 random indices ≤ 60903 all have rank ≤ 3.
  - Indices 60900–60903 have rank 3 and indices 60904–60910 have rank 4.
  - Result: 0 bad.

## C. Findings

1. **(cosmetic)** The §4 direct-factor exclusion is redundant. §5 counts every P with the given (I, Z), including those with direct factors, so §4 can be shortened to a remark.
2. **(cosmetic)** The supplied mechanical screen (`P7_s1_screen.g`) checks only the sharp example of order 2048 and a few controls. It has no bearing on the order-2^10 exclusion, and I gave it no weight.
3. **(cosmetic / fixable)** The author's control for the m = 9 rank cut-off checks only the interval endpoints, so it relies on the catalogue's internal ordering by rank. Finding 8 supports that ordering with a random sample. A sentence citing the SmallGroups(512) ordering by rank (Eick–O'Brien) would make the proof self-contained.
4. **(cosmetic)** The census of |Aut| for orders ≤ 256 is imported from earlier verified rounds (P6_ver1). Finding 8 adds an independent spot check.

No counterexample was found, and no logical gap was found.
