# L5 draft — `leaf_O6_plane_s1_eq` (residual cells E4b, E4c, E2b, E2c, E2d)

Status: **partial.**
- E2c is CLOSED.
- The cyclic part of E2d is CLOSED.
- E4c is reduced to H/A noncyclic.
- In every image-2 cell, the sub-cell D ≤ H is CLOSED.
- The rest is split into exhaustive, smaller residual cells (§5).

Nothing here uses the do-not-cite lists of `aletheia/CONTEXT.md`. The facts cited are:
- L3 `leaf_O6_draft.md` §1 and §8 (setup);
- c4 H2.1 (CD-lattice facts: the products of optimal pairs are optimal, and the partners lie in P);
- F4, F15 (CASETREE §3);
- Lemma A (odd elements have order ≥ 4; involutions of G_i lie in K);
- Lemma C (exterior involutions occur on all lines or on none);
- accepted L4b Lemma 1, Lemma 2 and Proposition 3.

## 0. Setting and notation (as in L4b)

The leaf hypotheses are planeEqual ∧ ¬sharedDirection.
- D = M∩N, with M/D ≅ C2² and N/D ≅ C4. The plane case gives H_M D = M, and s = 1.
- Equal weight: m(D) = m(M) = m(N) = m(G_i) = m(P) =: m.

Subgroups:
- A = H_D, E = K_D = Z(A).
- H = H_N, B = K_N = Z(H) = C_N(H).
- C = K_M = Z(H_M), I = B∩C.
- H_i = H_{G_i}, B_i = K_{G_i}.

Basic facts:
- A = H_M ∩ H and E = CB.
- q := [H_M:A] = [H:A] = [E:B] = [E:C] = [B:I] = [C:I] ≥ 4.
- imageN := [HD:D] ∈ {2,4}.
- Optimal-pair partners lie in P: C_P(E) = A, C_P(B) = H, C_P(H) = B, C_P(C) = H_M.
- L_N = H∩D and L_M = H_M∩D.

Every optimal pair (X, C_D(X)) of D has X ≤ A. This holds because A = H_D is the top of the CD lattice of D, and the lattice is closed under products (c4 H2.1). Any pair (X, Y) of D with Y ≤ C_D(X) has |X||Y| ≤ m(D).

The residual cells, as defined in L4b:

| cell | definition |
|---|---|
| E4b | imageN = 4, q = 4, A nonabelian (Lemma 2: H/A ≅ C4) |
| E4c | imageN = 4, q ≥ 8 |
| E2b | imageN = 2, q = 4, H/A ≅ C2² |
| E2c | imageN = 2, q = 4, A nonabelian, H/A ≅ C4 |
| E2d | imageN = 2, q ≥ 8 |

## 1. Proposition T1 (a cyclic top forces q = imageN = 4)

**Proposition T1.** If H/A is cyclic, then q = imageN = 4.

*Proof.*
1. Write H = A⟨h⟩. Let α be the automorphism of the abelian 2-group E induced by conjugation by h (E = Z(A) is normal in H). Write E additively and put X_j := (α^j − 1)E = [E, h^j].
2. Since E = Z(A), C_E(h) = C_E(H) = E ∩ C_P(H) = E∩B. Also B ≤ E, because E = CB. So C_E(h) = B, and |X_1| = [E:C_E(h)] = [E:B] = q.
3. **Norm lemma.** Suppose X_j ≠ 0. X_j is α-invariant, and ⟨α^j⟩ is a 2-group acting on the 2-group X_j, so α^j has a nonzero fixed vector in Ω_1(X_j). Such an x satisfies (1+α^j)x = 2x = 0. Since X_{2j} = (α^{2j}−1)E = (1+α^j)X_j, this gives |X_{2j}| ≤ |X_j|/2. By induction, |X_{2^k}| ≤ max(1, q/2^k). (GAP screen, §7: holds for every abelian E of order ≤ 64 and every 2-element of Aut(E).)
4. Let j = imageN. HD/D ≅ H/L_N is a quotient of the cyclic group H/A of order j, so h^j ∈ L_N ≤ D. Also h has order q modulo A (|H/A| = q). Put Y := A⟨h^j⟩ ≤ D.
5. The pair (Y, C_E(h^j)) is a commuting pair in D, since E = Z(A) and C_E(h^j) centralises h^j. Its weight is |A|·(q/j)·|E|/|X_j| ≥ |A|·(q/j)·|E|·(j/q) = |A||E| = m(D), using |X_j| ≤ q/j from step 3.
6. Weight ≤ m(D) forces equality, so the pair is optimal in D. Hence Y ≤ A, i.e. h^j ∈ A, so q | j.
7. Since j ≤ 4 ≤ q, we get q = j = 4. ∎

**Corollaries.**
- **E2c is CLOSED.** There H/A is cyclic but imageN = 2 ≠ 4.
- **E2d with H/A cyclic is CLOSED**, for the same reason.
- **E4c reduces to H/A noncyclic.** Cyclic H/A would force q = 4.
- E4b is consistent with T1: imageN = q = 4.

(Prop. 3 of L4b is the special case "A abelian" combined with a different obstruction. T1 needs no hypothesis on A.)

## 2. Proposition T2 (image 2 forces D ⊄ H)

**Proposition T2.** If imageN = 2, then D ≰ H. Equivalently: [N:H] ≥ 4, L_N < D, and [M:H_M] ≥ 4.

*Proof.*
1. Let K := MΦ(P), the preimage of the index-2 subgroup 2C4 ≤ P/M (L3 §8). Let t generate N modulo D, and put N_0 := K∩N = D⟨t²⟩.
2. imageN = 2 means HD = N_0. Suppose D ≤ H. Then H = N_0.
3. Take u ∈ U∖R (L3 §8 notation). Then [u,t] ∈ R, and [u,t²] = [u,t]² = 1. Also [u,D] = 1. Hence u ∈ C_P(N_0) = C_P(H) = B.
4. Each lift h_i ∈ H_i∖H acts on B by b ↦ b·z_i^{λ_i(b)}, with {z_1,z_2,z_3} = Z∖1 (§8). If h_i is odd, i.e. h_i ∉ K, then [u,h_i] = [u,t] ≠ 1, so [u,h_i] is the fixed element [u,t] ∈ Z. Distinct lines have distinct z_i, so **at most one lift is odd**.
5. y = h_1h_2h_3 represents t modulo N_0, so y is odd. Hence exactly one lift is odd, say h_3.
6. Odd elements have order ≥ 4 (Lemma A). So H_3∖H contains no involution, since H_3 = H ∪ h_3H and h_3H consists of odd elements.
7. The lines are isomorphic: G_i ≅ G_j (Lemma C setup), and the CD top is characteristic. Hence H_i ≅ H_j, so the H_i all have the same number of involutions. Each H_i contains the common subgroup H, so the number of involutions in H_i∖H is the same for every line. Line 3 has none, so no H_i∖H contains an involution.
8. On an even line i, H_i ≤ K∩G_i. Moreover |H_i| = 2|H| = 2|N_0| = |P|/4 = |K∩G_i|, so H_i = K∩G_i.
9. By Lemma A every involution of G_i lies in K, hence in H_i. Every involution of H_i lies in H ≤ N, by step 7.
10. So G_i∖N has no involution, contradicting F4 (a minimum witness has exterior involutions; by Lemma C they occur on every line). ∎

**Corollary.** E2b, and the image-2 part of E2d, require [D:L_N] ≥ 2.
- In E2b, L_N = A⟨x⟩ with x ∈ D, [L_N:A] = 2 and C_E(x) = B.
- So E2b requires [D:A] ≥ 4.

## 3. The image-2 parity dichotomy (all image-2 residuals)

Steps 3–5 of T2 do not use D ≤ H. In image 2, H ≤ HD = N_0, and u centralises N_0, so [u,H] = 1 and u ∈ C_P(H) = B. The parity count in steps 4–5 then applies unchanged.

Hence for every image-2 cell, u ∈ B and at most one lift is odd. Exactly one of the following holds:

- **Case I (one odd line, say line 3).**
  - No H_i∖H contains an involution.
  - All exterior involutions on line i lie in (K∩G_i)∖(N ∪ H_i) = h_iHD ∖ h_iH (even lines), or the analogous set on line 3.
  - Every exterior involution g satisfies [B : C_B(g)] ≥ 4. Otherwise (H⟨g⟩, C_B(g)) would have weight ≥ m, hence be optimal in G_i, forcing g ∈ H_i.
  - λ_3(u) = 1 and λ_1(u) = λ_2(u) = 0.
- **Case II (all lifts even).**
  - The lifts can be renormalised to h_i ∈ (M∩G_i)∖D, multiplying by t²d′ ∈ H.
  - Then y = h_1h_2h_3 ∈ D∖L_N satisfies [B,y] = Z.
  - u ∈ B_1∩B_2∩B_3.
  - Each λ_i is P-invariant.

In both cases H_M·H is a CD member of P with C_P(H_M H) = I. Its weight is |H_M H|·|I| = q²|A|·|E|/q² = m. In image 2, H_M H ≤ K and H_M H D = K.

I could not close either case in the time available.

## 4. E4b (imageN = q = 4, A nonabelian, H/A ≅ C4)

Known constraints:
- Lemma 1 (accepted L4b): L_M = L_N = A, and P/A ≅ D/A × C2² × C4 is abelian, so P′ ≤ A.
- T1 is satisfied with equality: X_4 = [E,h⁴] = 0 and |X_2| = 2.
- [D:A] ≥ q/2 = 2.

Prop. 3 uses E = A at two steps, namely "H′ = [E,h]" and "H_M′ = Z". For A nonabelian, H′ = A′[A,h][E,h], and neither step transfers.

The cell remains **OPEN**.

A YES witness in E4b must satisfy all of the following:
- E = Z(A) < A, and C_P(E) = A.
- H/A ≅ C4 acts faithfully on E with |[E,h]| = 4 and |[E,h²]| = 2.
- H_M/A ≅ C2².
- H∩D = H_M∩D = A.

## 5. Refined exhaustive split (replaces the L4b row)

| cell | condition | status |
|---|---|---|
| E4a | image 4, q = 4, A abelian | CLOSED (L4b, accepted) |
| E4b | image 4, q = 4, A nonabelian, H/A ≅ C4 | **OPEN** (constraints §4) |
| E4c-cyc | image 4, q ≥ 8, H/A cyclic | **CLOSED** (T1) |
| E4c-nc | image 4, q ≥ 8, H/A noncyclic | **OPEN** |
| E2a | image 2, q = 4, A abelian, H/A cyclic | CLOSED (L4b, accepted) |
| E2c | image 2, q = 4, A nonabelian, H/A cyclic | **CLOSED** (T1) |
| E2d-cyc | image 2, q ≥ 8, H/A cyclic | **CLOSED** (T1) |
| E2b-DH, E2d-DH | image 2, D ≤ H | **CLOSED** (T2) |
| E2b-I / E2b-II | image 2, q = 4, H/A ≅ C2², [D:A] ≥ 4, Case I / II of §3 | **OPEN** |
| E2d-I / E2d-II | image 2, q ≥ 8, H/A noncyclic, D ≰ H, Case I / II | **OPEN** |

Exhaustiveness:
- imageN ∈ {2,4} and q ≥ 4.
- For q = 4, H/A ∈ {C4, C2²}.
- For E2b with [D:A] = 2: L_N = A⟨x⟩ ≤ D and [D:A] = 2 give D = L_N ≤ H, so T2 applies.
- Cases I/II are exhaustive by the parity count of §3.

## 6. Transfer notes

- T1's argument uses only the following: A = H_D and E = K_D in the equal-weight case m(D) = m(N); H/A cyclic; and h^{imageN} ∈ D. It therefore applies verbatim to any equal-weight leaf with N/D cyclic, e.g. the **line** variants and `O6_line_evenEven_s1_big`, whenever those leaves have m(D) = m(N) and H_D = H∩H_M.
- T2's parity count (u ∈ B, at most one odd lift) uses only image 2, H ≤ N_0 and the §8 action formula. It should transfer to `O6_plane_s1_strict` with image 2, once the strict-weight analogue of "C_P(H) = B" is checked.

## 7. GAP screen

`L5/o6eq_norm.g` (output `L5/o6eq_norm.out`) covers every abelian group E of order 2^n, n ≤ 6, and a conjugacy-class representative α of a Sylow 2-subgroup of Aut(E). For j = 1, 2, 4, … it checks:
- |[E,α^j]| ≤ |[E,α]|/j, and
- |[E,α^{2j}]| ≤ |[E,α^j]|/2 whenever [E,α^j] ≠ 1.

Result: see the final line of the `.out` file, reported in §8.

## 8. GAP result

`norm lemma: tested 4580 fails 0`. This covers all abelian groups of order ≤ 64 and all Sylow-2 class representatives of Aut, for every j. It finished in about 1 minute. The "unbound global" warning concerns `b` inside a lambda and is harmless.
