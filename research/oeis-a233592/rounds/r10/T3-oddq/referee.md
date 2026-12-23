# Referee report: r10 T3-oddq, session 2 final report

Referee: adversarial, different model family. Scope: `s2/report.md`, plus the session-1 material it carries forward.
Rules applied: exact arithmetic only, and every claim compared against NB1–NB30, `notes/math.md` and the upstream Lean.
All my files are in `referee/`: `check.py` → `check_out.txt`, and `endpoint_word.py` → `endpoint_word_out.txt`.

## Mechanical screen

The team scripts were re-run with `py -X utf8 -B`:

| Script | Result |
|---|---|
| `s2/parity_tree.py` | Matches the report: L=13/4 depth 5 has 0 nodes; L=4 depth 4 has 6 interior nodes and 0 endpoints. |
| `s2/class_div.py` | Matches C3 (affine digits). |
| `s2/census.py` | Matches C4 exactly (2481/214/144/11/5/0 rows, 0 with c' dividing t, same parity splits); fixed-divisor check 37500 pairs, 0 fails. |
| `s2/b_parity.py`, `s2/phi_den.py` | Run. `phi_den` first odd denominator is (21,1,7,3723/346), as reported. `b_parity` prints `first_even None` even though it lists even samples (q=21, j=1); this is a cosmetic bookkeeping bug, and the dead-end conclusion is unaffected. |
| `s1/verify_lemmas.py` | `ALL_ASSERTS_PASSED`; far box 344 = 158 + 186. |
| `r03/A-fargap/caps.py 4 10000 4 1` | Six classes, no endpoint, as in the report. |

My own exact checks (`referee/check.py`):

- **P1.** 20000 random (u ≡ 5 mod 8, A, C) with |A|, |C| < 10^6 gave even v2(N) in every case. Every odd q ≤ 20000 gives c odd and u ≡ 5 (mod 8).
- **P2 identity.** I checked the general continuant-norm identity N(U_n) = (-1)^n P^2 / ∏_{i=1}^n ν_i, with U_n ∈ Z[√k]. It held on 4547 steps of real orbits, for every nonsquare k < 400 and up to 12 steps. On good tails (k = 2, 3, 5, 6, 8, 11), N(U_N) = 2Pj/c exactly.
- **P5.** Every odd q ≤ 40000 and every |r| ≤ 30 passed, with 0 failures.
- **P7.** gcd(c, q-1) = 1 for every q ≡ 5 (mod 10) and every q ≡ 23 (mod 30) up to 2·10^5. Also 5 ∤ q(q+4) for **every** q ≡ 23 (mod 30); see the P7 verdict below.
- **Tree replication.** I rebuilt the cap tree with the digit forms recorded and evaluated the suffix valuations directly on q in each class, without the script's "variable ⇒ both parities" rule.
  - The six L=4 classes really do show both parities.
  - At L=5, depth 4, there are 117 nodes. 116 show both parities, and the one constant node (3603 mod 15054) has even parity, as reported.
- **Endpoint index (error found).** The single L=5, depth-4 endpoint (q ≡ 657 mod 10080) has path (2, 5/4, 9/5, 224/405 ; 2z = 1/6272). That is three interior steps, then the i = 3 endpoint, so **N = 6, not 5**.
  - The word is b_5..b_1 = q-1, (q-3)/2, (2q-14)/5, (2q-18)/9, (45q-445)/224, which is five digits b_1..b_5.
  - In A-fargap C2, an interior node at depth p is Z_{N-p}, and the endpoint is tried at i = 3. So N = p + 3; the r03 referee states the same.
  - `parity_tree.py` labels N = len(path) + 2, which is off by one.
- **Endpoint realizability (`endpoint_word.py`).** I reconstructed x_1 backward from α in Q(q)(S) with sympy. The rational part of 1 + 1/x_1 has a degree-4 numerator with no integer roots. So x_0 = m(1 + 1/x_1) can never equal √k, and the word yields no hit for any q. The endpoint is therefore dead, but for this reason, not for the reason the report gives.

## Line-by-line verdicts

**P1 — accept.** The proof is correct: q(q+4) ≡ 5 (mod 8), c odd and u ≡ 5 (mod 8). If α = γ, A_1^2 − uC_1^2 ≡ 4 (mod 8); if α ≠ γ, the smaller square dominates. This is the standard fact that 2 is inert in Q(√u) for u ≡ 5 (mod 8), so it is close to textbook, but it is correctly proved.

**P2 — accept.**
- The derivation is correct:
  - U_n = ∏(b_i + y_i) and U_n' = (−1)^n ∏ frac(x_i).
  - b_i + y_i = b_i / y_{i+1} and frac(x_i) = b_i / x_{i+1}, so N(U_n) = (−1)^n P^2 / ∏ν_i.
  - From θ: ∏E_i = 2Pj/c, and E_i = b_i^2 / ν_{i+1}.
- Hence N(U_N) = (−1)^N 2Pj/c. This is the dossier's §2(d), with the sign now justified.
- With c odd, c | Pj, so c' | P. Then v2 = 1 + v2(P) + v2(j) must be even, so v2(P) + v2(j) is odd.
- This is correct and new. It is honestly labelled as not contradictory.

**P3 — trivial_or_known.**
- The upper bound is NB1 rounded for odd q, which the report itself concedes.
- b_{N-1} = α y_{N-1} follows from y_N = α − q = q/α. Then y_{N-1} > 1/2 gives b_{N-1} ≥ (q+1)/2.
- This is correct but a one-line remark.

**P4 — trivial_or_known.**
- `sieve` (upstream R2.H2.R1, lines 111–115) has no parity hypothesis. Its inputs are c ≤ q+1, j < c and the tail cap. NB1 gives w > 2j, and NB9 (A-fargap C3) gives w > 13j/4 for odd q.
- The box is correct, but it only restates the parity-free form already used in r03 (A-fargap, D-oddq). It is correctly cited.

**P5 — accept.**
- (q+r)(q+4−r) = q(q+4) + r(4−r), so gcd(c, q+r) | r(r−4). Substituting r = 1−h gives (h−1)(h+3), and 2 ≤ h ≤ (q+1)/2 follows from P3.
- h=2 gives 5, and h=3 gives 12, whose odd part is 3. Since c' > 1 is odd, c' | t forces c' = 5 or 3 respectively, with the stated ratio lists.
- This is elementary and correct. The same remainder trick appears in A-fargap C7 (gcd(fq−e, q(q+4)) | e(e+4f)). The application to the last pre-tail digit is new.

**P7 — minor.**
- The core is correct:
  - On the h=2 paths, the node with 1/a = 2 and b = −1/4 and the child h = 5/4 give U = (q−3)/2. This matches the A-fargap C3 table.
  - For q ≡ 5 (mod 10) or q ≡ 23 (mod 30), t = q−1 is prime to 5, so P5 gives gcd(c, t) = 1 and c' ∤ t.
- Two corrections are needed:
  - (a) gcd(c, q−1) = 1 is a property of **every** q in these classes. Only the identification t = q−1 uses the certificate (w ≤ 4j, q ≥ 10000).
  - (b) The bold "5 does not divide c" for q ≡ 23 (mod 30) is vacuous as a hit consequence. Here q ≡ 3 (mod 5) and q+4 ≡ 2 (mod 5), so 5 ∤ q(q+4) and 5 ∤ c for every such q, hit or not. The detour through U = (q−3)/2 and gcd | 21 is valid but proves nothing new, and it should not be presented as a constraint coming from the hit.
- The claim that the three h=3 classes are ≡ 5 (mod 30) is correct.

**P8 — minor.**
- The conclusion is correct: the parity bit deletes no node, because the early digits and j are undetermined. That follows already from P2 having free factors, so the "both parities" analysis is not needed for it.
- One step is false as written: for "5 mod 10, k even, v2(t) = 2", the counterexample is k = 2 (t = 24, v2 = 3). The correct statement is v2 ≥ 2. The parity split still holds.
- `parity_tree.py` assigns {0,1} to any "variable" digit and ignores correlation between digits. My direct evaluation confirms both parities for all six classes, so the claim survives, but the script alone is not a proof.
- The indexing correction (open non-distinguished n=5 is onset 6, and a counterexample has N ≥ 6 pending merge) is consistent with LEARNINGS and the filed PRs.
- This is essentially a dead-end record filed as PROVED.

**C-census — minor.**
- The counts reproduce exactly, and the 0 rows with c' | t in the two h=2 classes are P7.
- The census does not impose w ≤ 4j or q ≥ 10000. In its other rows, q+r is not necessarily the last digit; it is just a gcd count.
- **Error (C5 and P9).** The L=5, depth-4 endpoint at q ≡ 657 (mod 10080) has N = 6, not N = 5. `parity_tree.py` mislabels N as len(path)+2; per A-fargap C2 it is len(path)+3. So "already excluded by the onset-5 closures" is wrong: N = 6 is exactly the open onset.
- The endpoint is nevertheless dead. In `referee/endpoint_word.py`, the rational part of 1+1/x_1 for the affine word has a degree-4 numerator with no integer root, so no √k can produce it.
- The handoff sentence "No such endpoint exists" refers only to L=4 and is literally true. But the report overlooked that L=5 already supplies the fully affine N ≥ 6 word it recommends starting from, and that this word dies to the rational-part test.

**D-parity-tree — accept (as a DEAD_END record).** It is consistent with my replication. The 13/4 tree is empty, and the L=4 and L=5 suffixes are not parity-constant except for one node, which is even. The shape probes reproduce, apart from the cosmetic `first_even None` print.

**R2.H1-open — accept.** No conjecture is offered, and the open status is stated correctly. There is no overclaim.

## Overall

**accept.**
- The new nontrivial results, P2 (odd total 2-adic valuation at an odd hit) and P5 (fixed-divisor bound for the last pre-tail digit), are correct and properly proved.
- P7, P8 and C-census need the corrections above:
  - 5 ∤ c is automatic for q ≡ 23 (mod 30).
  - In P8, v2(t) ≥ 2, not = 2.
  - The L=5 endpoint has N = 6. It is killed by the nonvanishing rational part of 1+1/x_1, not by onset 5.
- R2.H1 remains open. Nothing in the report closes a case or advances S.
