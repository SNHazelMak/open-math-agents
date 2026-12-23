# Referee report: c4 / test1, H2 "two-sided Chermak–Delgado deficit" (gpt-6.3-astra)

Role: adversarial referee from a different model family. Notation follows c3 H5 and `aletheia/CONTEXT.md`: D=M∩N, U=Ω1Z(M), W=Ω1Z(N), R=Ω1Z(P), S=Ω1Z(D), r, d, s, q=[H_M:H_D], b=[H_{G_v}:H_N].

## 1. Mechanical screen

**Candidates and evaluator.** No candidate `.g` witness files were submitted, which is correct for a disproof-track strategy. The evaluator therefore has nothing to run.

**Reruns of the author's scripts.** All 13 scripts were rerun with `run.ps1 <name> 550/560`. Outputs are in `referee/rerun_*.out`.

| script | result vs author's .out |
|---|---|
| local, operator, exchange, comm, proper, near, normal | identical (ignoring blank lines) |
| triple, scan, archive, sections, cyclic, phi | differ only in how many groups were visited before the CPU-time caps. All assertions held; no `Error` or break. |

- The scan statistics confirm the author's coverage caveat: `eqD=0`, `interval=0` and `strict=0` on every matched marking through order 512.
- The interval and cover assertions are therefore exercised only in the local and section controls, never on an Id-matched marking.
- `proper` reproduces the DEAD_END control SG(128,2264): stats [1,0,0,0,1,1].

**Independent referee test.** Script: `referee/ref_cd.g`; output: `referee/ref_cd.out`.

The test recomputes every CD lattice intrinsically in the subgroup X. It closes the element-centralizer blists of X under intersection and takes the maximum of |A||C_X(A)|. It does not use the author's ambient `Polar4` lattice. It also asserts that H ⊇ every member ⊇ K, C_X(H)=K and Z(H)=K.

Coverage: all of orders 16 and 32, SmallGroups 64 #1–117, every 38th group of order 128 and every 1301st group of order 256, within CPU caps.

- **H2.1.** For every N ⊴ P with P/N ≅ C2² and m(G_v)=m(N), H_{G_v}=H_N for all three v (8 such planes):
  - asserted m(P)=m(N);
  - asserted that every CD member A of P has A≤N or AN=P. Exterior ambient members occurred 4 times, all full-projection.
  - In each G_v, asserted that every pair (A,C_{G_v}(A)) with both coordinates outside N has weight ≤ m/4 (112 pairs) and one-exterior pairs have weight ≤ m/2.
  - All passed.
- **H2.3, interval and length.** For every normal D⊴X with m(D)=m(X) (733 instances):
  - asserted C(X)∩[K_D,H_D] = C(D);
  - asserted len[K_X,H_X] = len C(D) + 2·len[H_D,H_X] and len[K_X,K_D] = len[H_D,H_X], via the duality A↦C(A).
  - All passed.
- **H2.3, cover lemma.** For every index-4 cover H_D⋖H_X (8 instances, at order 256):
  - asserted that H_X/H_D and K_D/K_X are elementary;
  - asserted that every g∈H_X∖H_D has C_{K_D}(g)=K_X.
  - All passed. In all 8 instances K_D was *not* elementary, which confirms the author's remark "even if K_D is not elementary".
- **H2.7, observational only.** The rank-one single-section hypotheses are too delicate to encode as assertions. Among 28 rank-one, b=2-type planes with m(G_v)=m(N), only coincident least members occurred:
  - ratio 2 with K_P equal to the common least member;
  - ratio 4 with K_P N = P.
  - Both match the H2.7 trichotomy, and no other pattern was seen.

**Limitation (shared with the author).** No small group realises the minimum-witness conjunction (Id-matched kernels, non-escaping, r=d=1, b=1). All computation tests local lemmas only.

## 2. Line-by-line review

**H2.1 (every witness / every C2²-quotient setting): accept.**

- Intersecting a commuting pair with G_v halves each coordinate at most.
- Pairs with both coordinates exterior to N inside G_v are bounded by m/4. The proof takes the join and meet with (H_N,K_N) and applies the CD inequality |A∨H||C∩K| · |A∩H||C∨K| ≤ m², with strictness on both sides because optimal coordinates lie in N.
- The case where both coordinates of an ambient pair project to distinct lines is closed by the same argument in P.
- Conclusion: m(P)=m(N), and every ambient optimal coordinate is ≤N or projects onto the whole plane. This was confirmed computationally.
- The result is new and general. It is the key input for the b=1 branch, where c3 H5.7 left it open.

**H2.2 (minimum witness, non-escaping, r=d=1, b=1): accept.**

- c3 H5.7 gives m(G_v)=m(N), and b=1 gives H_{G_v}=H_N, so H2.1 applies.
- If H_M ≤ D, then C(M)=C(N)=C(P) share the least member. Descent (round-2 Lemma 10) by that common characteristic subgroup contradicts minimality.
- No use of s was made.

**H2.3 (local lemmas plus the b=1, r=d=1, s≥2 branch): accept, minor.**

- When m(D)=m(X), the interval [K_D,H_D] of C(X) is exactly C(D). The length identity follows from modularity (Jordan–Dedekind) and the centralizer duality. Both were checked computationally.
- Cover lemma: a cyclic H_X/H_D of order 4 is impossible, since g² would fix a strictly larger subgroup and produce an intermediate member. Elementary K_D/K_X follows by duality.
- Application to s≥2:
  - c3 forces q=4 and s=2;
  - H2.1 removes intermediate members;
  - the cover lemma excludes the cyclic projection of H_N/H_D;
  - S≤K_N;
  - the rigidity (t−1)S≤R follows from commuting actions with the single line (t−1)U.
- Minor: the constant-rank-two description of both quotients is asserted rather than displayed in full detail, but it follows from the cover lemma applied to M and N separately.

**H2.4–5 (minimum witness, b=1, s=1): accept.**

- Ratio m(P)/m(D) ∈ {1,4}.
- The three least members coincide because λ_i(z_j)=0, since C_W(M)≤K_Y.
- Ratio 2 is excluded by the pair (H_D K_M, T_0).
- The interval isomorphism X↦(X∩D)W, with inverse C↦(C∩F)K_M, uses W∩F=R and C∩F∩K_M=T. I checked both identities.
- K_N cannot project onto the generator line: the pair (⟨A,u,k²⟩,⟨B,u,k²⟩) already has weight m(N).

**H2.6 (minimum witness, size bounds): accept, minor.**

- I verified each step:
  - the r=1 index-two obstruction;
  - transport of the elementary atom, using |Φ(M/A)| = |Φ(D/A)| < |Φ(N/A)|;
  - commuting atoms give [A:C] ≥ 16;
  - non-commuting atoms give γ3(H_X)=γ3(A), hence class ≤ 2, Φ(H_X) ≤ R and dim R ≥ 3;
  - D=L is impossible;
  - [C:S] > a.
- Arithmetic: 2^16 for r=d=1, b=1, s≥2, and 2^17 for r=d=2. The latter improves c3's 32768. The commuting sub-branch actually gives 2^19, so the stated bounds are safe minima.
- Minor: in branch 2 the wording "[S,P]≤R" is not justified for r=2. The needed inclusion [C,H_N]≤I follows instead from S≤K_N, so [S,H_N]=1. The conclusion stands.

**H2.7 (rank-one, b=2 single section; every marking satisfying the local hypotheses): accept.**

- Independent characters give three distinct least members and ratio 1.
- Equal characters give ratio ≥2 via H_{G1}H_{G2}. Ratio 2 occurs exactly when K_P is the common line member, and ratio 4 otherwise, with K_P N=P (by H2.4's computation).
- The observations in the test agree.

**H2.8 (minimum witness): accept.**

- H_M ⊄ D:
  - for r=2, the common-image-line argument makes y act with rank ≤1, contradicting P3;
  - for r=1, [B,M] ≤ [B,N] gives descent.
- In the case r=d=1, b=2, q=2: K_{G0}=I and H_{G0}=H_M H_N. Coincident characters are impossible, and an extra even lift exists.

**H2.9 (minimum witness, d=1, s≥2, full cyclic projection): accept, minor.**

- This extends c3 H5.5 from r=2 to every r. The commutator chain [K_M,M]=[K_D,D]=[K_N,N]=[K_{G_i},G_i] checks.
- Minor: it is a fairly direct extension of H5.5.

**H2.10 (every Case-2 marking): accept.**

- The counting 2[R∩B0:R∩T0] ≤ [B0:T0], together with W∩B0=R∩B0 when Z⊄B0, gives Φ(P) ≠ Φ(N)[W,M]. This is correct and elementary.
- The closing "Equivalently useful…" remark is **not proved**: three rank-one actions on N/Φ(N) imply [W,P]≤Φ(N).
  - For commuting unipotent x and y, (1+a)(1+b)−1 = a+b+ab, so "the third is the sum of the first two" needs ab=0, which is not shown.
  - The step "both contradict H2.10" is also only sketched.
  - This is a side remark and does not affect the H2.10 statement.

**H2.tests (COMPUTED): accept.** The tests reproduce, with only CPU-cap noise. The author is honest that no small row tests the minimum-witness conjunction.

**H2.gap (DEAD_END): accept.** SG(128,2264) reproduces, and the list of open alternatives is honest.

## 3. Assessment

H2 delivers rigorous and genuinely new structure for the non-escaping d=1 branch of a minimum witness:

- H2.1 is a clean ambient-equality theorem in CD-lattice language, closing the b=1 ambient question left open by c3 H5.7.
- H2.2 shows H_M N=P.
- H2.3 excludes the cyclic sub-case when s≥2.
- H2.6 gives |P| ≥ 65536 (r=d=1, b=1, s≥2) and |P| ≥ 131072 (r=d=2).

It is **not** a global disproof. Still open:

- the s=1 branch, which has an explicit interval isomorphism but no contradiction;
- the plane-transport alternatives;
- rank-one with b=2 and independent characters;
- the escaping-W branch.

Overall verdict: **accept**, for H2.1–H2.3, H2.6 and H2.8.
