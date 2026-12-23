# Ltw2 (round 21, leaf L_twist, PROOF direction, cycle 2) — generator (obstruct)

Status: **partial**. Parts (1)–(3) below are proved theorems. They give an exact "inner-size budget" identity that every twisted orbit must satisfy. Part (4) is a computational negative result: |Inn| is **not** a monotone invariant of F_A, even under the cycle-local hypotheses E > exp A and exp W = E. No monotone invariant was found.

## Notation

- P is a finite group, Z = Z(P), Z_2 = Z_2(P) (second centre), B = Aut(P) and Inn = Inn(P) ≅ P/Z.
- A is a finite abelian group with m = exp A, and M = Hom(A, Z) (written additively).
- B acts on M by postcomposition, b·φ = b∘φ. F = F_A(P) = M ⋊ B.
- M^B is the fixed submodule.
- W = Z(B) ∩ C_B(M). This is the set of central automorphisms of P that fix every element of Z[m] = Ω_{m}(Z), the m-torsion of Z. Indeed, the images of all φ ∈ M generate Z[m], because A has a cyclic direct factor of order m.
- Y = Y(P) = (Z_2/Z)^B is the set of cosets gZ ∈ Z_2/Z with b(g)g^{-1} ∈ Z for all b ∈ B.
- A *twisted orbit* is a sequence of finite groups P_0, P_1, …, P_n ≅ P_0 (n ≥ 1) with P_{i+1} ≅ F_{A_i}(P_i), where the A_i are nontrivial finite abelian groups. A *twisted 2-orbit* is one in which all P_i are 2-groups.

## Claim

Let P be a finite group and A a finite abelian group, with notation as above.

**(1) Centre and inner size of F_A(P).** Z(F_A(P)) = M^B × W. Moreover W ∩ Inn = Z(B) ∩ Inn ≅ Y = (Z_2(P)/Z(P))^{Aut P}. Consequently

  |Inn F_A(P)| / |Inn P| = |M : M^B| · |B : Inn(P)W| / |Y|.        (★)

**(2) Budget identity on orbits.** For every twisted orbit P_0 → … → P_n ≅ P_0 (with B_i, M_i, W_i, Y_i formed from P_i and A_i):

  Σ_{i=0}^{n-1} log_2|Y_i| = Σ_{i=0}^{n-1} ( log_2|M_i : M_i^{B_i}| + log_2|B_i : Inn(P_i)W_i| ).

**(3) Necessary condition for twisted 2-orbits.** In a twisted 2-orbit every Aut(P_i) is a 2-group. Every nonabelian member then has |Y_i| ≥ 2. Hence the right-hand side of (2) is at least the number of nonabelian members. In particular, in every twisted 2-orbit containing a nonabelian member, at least one member P_i satisfies one of the following:
- (a) Aut(P_i) does not fix Z(P_i)[exp A_i'] pointwise, for some cyclic factor A_i' of A_i; more precisely M_i^{B_i} ≠ M_i;
- (b) Aut(P_i) ≠ Inn(P_i)·W_i. That is, P_i has an outer automorphism class not represented by a central automorphism that fixes Z(P_i)[exp A_i] pointwise.

Every nonconstant twisted 2-orbit consists of nonabelian groups (g20 Ltc: abelian members occur only in the constant orbits 1 and C2). For such orbits the total "budget" Σ_i(log|M_i:M_i^{B_i}| + log|Out(P_i) : image of W_i|) equals Σ_i log|Y_i|. This total is ≥ n and ≤ Σ_i log|Z_2(P_i)/Z(P_i)|.

**(4) Computational fact (|Inn| is not monotone).** The quantity val(P,A) := log_2(|Inn F_A(P)|/|Inn P|) can be negative:
- val(SD16 = SmallGroup(16,8), C2) = −1.
- Even under the cycle-local hypotheses E := exp Z(P) > exp A and exp W = E (both forced on every edge of a nonconstant twisted 2-orbit by g19 U1), val(SmallGroup(128,62), A) = val(SmallGroup(128,70), A) = −1 and val(SmallGroup(128,68), A) = 0, for A ∈ {C2, C2²}.
- On all qualifying pairs with |P| ≤ 64, val ≥ 1. These are the pairs where P is nonabelian, Aut P is a 2-group, A ∈ {C2, C4, C2², C8}, E > exp A and exp W = E. There are exactly 4 such pairs: (64,28) and (64,30) with A = C2, C2².

So neither |Inn P| nor |P : Z(P)| is a monotone invariant of the maps F_A restricted to the cycle-local hypotheses. Any monotone-invariant proof of non-existence of twisted 2-orbits must use more than E > m, exp W = E and "Aut is a 2-group".

## Proof

**(1a) Centre.** Write elements of F as pairs (φ, b), with product (φ,b)(ψ,c) = (φ + b∘ψ, bc).
- Since (φ,b)(ψ,1) = (φ + b∘ψ, b) and (ψ,1)(φ,b) = (ψ + φ, b), the pair (φ,b) commutes with all (ψ,1) iff b∘ψ = ψ for all ψ ∈ M, i.e. b ∈ C_B(M).
- Since (φ,b)(0,c) = (φ, bc) and (0,c)(φ,b) = (c∘φ, cb), the pair (φ,b) commutes with all (0,c) iff c∘φ = φ for all c ∈ B and bc = cb for all c, i.e. φ ∈ M^B and b ∈ Z(B).

Both families generate F, so Z(F) = {(φ,b): φ ∈ M^B, b ∈ Z(B) ∩ C_B(M)} = M^B × W. It is a direct product because its elements commute. Hence |F/Z(F)| = |M : M^B| · |B : W|. (This agrees with g20 Ltc_rev §(2) and g19 U1_gen §1.)

**(1b) W ∩ Inn.** An inner automorphism c_g fixes Z pointwise, so c_g∘φ = φ for all φ ∈ M. Hence Inn ≤ C_B(M) and W ∩ Inn = Z(B) ∩ Inn.

For b ∈ B we have b c_g b^{-1} = c_{b(g)}. Hence c_g ∈ Z(B) iff c_{b(g)} = c_g for all b, iff b(g)g^{-1} ∈ Z for all b. The isomorphism Inn ≅ P/Z, c_g ↦ gZ, therefore maps Z(B) ∩ Inn onto (P/Z)^B. Each B-fixed coset gZ is in particular fixed by all inner automorphisms, so it is central in P/Z, i.e. g ∈ Z_2. Thus (P/Z)^B = (Z_2/Z)^B = Y.

**(1c) Formula (★).** We have |Inn·W| = |Inn||W|/|Inn ∩ W| = |Inn||W|/|Y|. Hence |B : W| = |B : Inn W| · |Inn W : W| = |B : Inn W| · |Inn|/|Y|. Dividing |Inn F| = |F/Z(F)| = |M:M^B||B:W| by |Inn P| = |Inn| gives (★).

**(2)** |Inn G| depends only on the isomorphism type of G. Since P_{i+1} ≅ F_{A_i}(P_i), (★) gives |Inn P_{i+1}|/|Inn P_i| = |M_i:M_i^{B_i}||B_i:Inn(P_i)W_i|/|Y_i|. The product over i = 0..n−1 telescopes to |Inn P_n|/|Inn P_0| = 1. Take log_2.

**(3)** Each P_{i+1} ≅ M_i ⋊ B_i is a 2-group, so B_i = Aut(P_i), a subgroup of it, is a 2-group. Indices are taken mod n, and P_n ≅ P_0.

If P_i is nonabelian, P_i is a nilpotent group with Z_2 > Z (Z_2 = Z would force the upper central series to stop at Z ≠ P). So Z_2/Z is a nontrivial 2-group on which the 2-group B_i acts. The number of fixed points is congruent to |Z_2/Z| ≡ 0 mod 2, and the identity coset is fixed. Hence |Y_i| ≥ 2.

Summing (2) over nonabelian members gives RHS ≥ #(nonabelian members) ≥ 1. A sum of nonnegative terms that is positive has a positive term, which gives (a) or (b). The equivalence of M^B ≠ M with "B does not fix Z[exp A'] pointwise for some cyclic factor A' of A" follows from M = ⊕_k Hom(C_{m_k}, Z) ≅ ⊕_k Z[m_k], with B acting diagonally. The upper bound holds because Y_i ≤ Z_2/Z. For nonconstant orbits, all members are nonabelian by g20 Ltc_rev (abelian members lie only in the constant orbits {1}, {C2}), so RHS ≥ n. ∎

**(4)** is a finite computation; see below.

## Computational checks (all run with GAP 4.16.1, autpgrp, timeout-limited)

Scripts and outputs are in `research\mo-27861\aletheia\g21\`.

- `Ltw2_check3.g` → `Ltw2_check3.out` (**PASS**). This is a direct verification of (1). It builds F = F_A(P) explicitly as a permutation/pc group (BuildFA, copied from g20 Ltc_check1.g) for P ∈ {(16,8), (64,28), (64,30), (128,45), (128,62), (128,68), (128,70)} and A ∈ {C2, C2²}. For each pair it checks three things:
  - |F/Z(F)|/|P/Z(P)| equals the right side of (★);
  - |Z(F)| = |M^B|·|W|;
  - Y computed as (Z_2/Z)^B inside P equals |Z(B) ∩ Inn| computed inside B.

  All 14 pairs agree. Sample lines:
  - `PAIR [16,8] A=[2] Y=2/2 |M:M^B|=1 |B:InnW|=1 formula=1/2 direct=1/2 ZFcheck=true`
  - `PAIR [128,62] A=[2] |ZP|=[2,4] Y=4/4 |M:M^B|=1 |B:InnW|=2 formula=1/2 direct=1/2 ZFcheck=true expZ(F)=4 |F|=1024`
  - `PAIR [128,45] A=[2,2] Y=4/4 |M:M^B|=4 |B:InnW|=16 formula=16 direct=16`
- `Ltw2_check1.g` with drivers `Ltw2_check1a.g` (orders 8–64) and `Ltw2_check1b.g` (128, partial) → `.out`. This computes val via |M:M^B|·|B:W| for all nonabelian P with Aut P a 2-group and A ∈ {C2, C4, C2², C8}. Orders 8–64: 248 groups. iB − iP (Inn Aut vs Inn) has minimum −3 and is violated in 29 groups. val also has minimum −3. The first violation is SD16.
- `Ltw2_check2.g` with drivers 2a (orders 8–64), 2b (64) and 2c (128) → `.out`. Same computation, filtered to E = exp Z(P) > exp A and exp W = E.
  - Orders 8–32: 0 qualifying pairs.
  - Order 64: exactly 4 pairs, all with val = +1.
  - Order 128, ids 1–~132 (run stopped at the time limit; **partial**): 36 qualifying pairs. val ∈ {−1, 0, 1, 2, 3, 4, 5, 6}, with val = −1 exactly at (128,62) and (128,70) (A = C2, C2²; Z = C2×C4, W ≅ C2³×C4) and val = 0 at (128,68).
- `Ltw2_ids256.g`: the list of 54,463 order-256 ids with Aut a 2-group (from the census), prepared but not scanned (time).

## Relevance

- The brief asked for a monotone invariant on F_A-orbits. (4) rules out the most natural candidate, |Inn P| = |P:Z(P)|, together with any proof that relies only on the cycle-local facts proved so far (E > m, exp W = E, Aut a 2-group). The violators at order 128 satisfy all those facts.
- (1)–(3) replace monotonicity by an exact conservation law. Around any twisted 2-orbit, the "loss" Σ log|(Z_2/Z)^{Aut}| ≥ n must be exactly repaid by the "gain" Σ (log|M:M^B| + log|Out P : image of W|).
- Therefore every nonconstant twisted 2-orbit must contain a member whose automorphism group either moves an element of Z(P)[exp A] or has outer automorphisms not coming from W. This is a verifiable per-member necessary condition, usable as a filter in the D1 / T1 / T2 searches.
- The violators (128,62), (128,70) and (128,68) are the natural test cases for a refined invariant, e.g. |Inn| corrected by log|Z_2/Z|.
