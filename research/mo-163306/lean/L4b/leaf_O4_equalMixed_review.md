# Review: `leaf_O4_equalMixed` (L4b)

**Verdict: `no_proof`.** The draft does not close `leaf_O4_equalMixed` and does not close any sub-branch. That status line is correct. Do not split the Lean leaf. Lemma J may be used as a helper. Lemma H's statement is true, but the written argument for its second sentence is not a proof; a two-line repair is recorded below. Section 4's transport is not a closure and must not be quoted as one.

## 1. Mechanical screen

Re-ran `lean/L4b/t5_chains.g` under GAP 4.16.1. Exit 0. The closure warnings on `j`, `mem`, `lt` are harmless unbound-global warnings. Output matches the draft exactly:

`RESULT T5 rec( dualfail := 0, fail := 0, groups := 88, intervals := 1151 )`

T5 only checks, on small groups, that CD covering-index multisets are chain-independent and that duality preserves cover indices. It does not see the leaf. The leaf hypotheses force `|P| >= 8192` (r11 Thm 18, conditional as in CONTEXT), already past SmallGroups; the draft's `|P| >= 2^17` is not forced here. c4 H2.6's `2^17` bound is for `(r,d)=(2,2)`, and its `2^16` bound needs `s >= 2`. This leaf is `(r,d)=(1,1)`, `s=1`. From L2 (1), `|P| = 16ea|X|` with `e,a >= 4` and `|X| >= |B| = 4a|I| >= 32`, so the index lower bound is only `2^13`. No direct configuration search was possible, and none was claimed.

The commutator identity `[u,t^2] = [u,t][u,t]^t` is the standard collection identity; centrality of `z = [u,t]` then gives `z^2`. No do-not-cite fact is used.

## 2. Citation audit

| Cited input | Status |
|---|---|
| Equal weight: `B,C <= BC = K_D <= X = H_D`, `(X,BC)` and `(HJ,I)` optimal, (1), (2) | L2 equal-weight section, accepted in `L2/leaf_O4_review.md`; CASETREE §2.1. Not a CONTEXT numbered theorem, but the authorized O4 toolkit. Not on the do-not-cite list. |
| `C_P(B)=H`, `C_P(C)=J`, `C_P(X)=BC`, `C_P(I)=HJ` | Same, from the optimal pairs. |
| `fixedRestriction` | Skeleton hypothesis of `equalMixed` for `a > 1`, `j=4`. |
| `U cap I = R` | L3 `leaf_O4_equalEven_review.md` §7: `j=4` puts an odd lift in `J`, so `C_U(J)=R`. Re-derived below. Not withdrawn. |
| F16 / c4 H2.1 (line image cannot be a CD member of `P`) | CASETREE, accepted. The draft cites the wrong L2 paragraph for this; the fact itself is allowed. |
| `C_P(N)=Z(N)`, `Z(M)=U` for `a>1` | F8 and L2 elementary-centre paragraph. The withdrawn claim `C_P(M)=Z(M)` is not needed: `C_P(M) <= C_P(B)=H <= M`. |
| L4 Lemmas 1, 3, 4 | Lemma 4 re-derived below and is valid. Lemma 1 is subsumed by `B <= X`. Lemma 3 is not used in a new closure. |
| L4 Theorem A1 | Correctly discarded. |

No use of CJ1, H8.4, C8, H4.3, H1.4, the r12 steps, lift-independence of raw squares, or the class-3 half of r8 Thm 21.

## 3. Step check

### §1. `kappa = 1`. Correct.

L2: in equal weight, `B,C <= K_D <= X = H cap J`. Thus `T_0 = B cap J = B`, `S_0 = C cap H = C`, `JB = J`, `HC = H`, and `kappa = [B:T_0] = 1`. L4's branches with `kappa = 2a >= 8` (A1, B1) are empty. Theorem A1 assumed `T_0 = IU < B` and proves nothing about this leaf. This correction should be kept.

### Lemma J. Proved.

`j = [J:L] = 4` and `JD = N` give `J/L ~= C4`, so `J_2 = L<t^2>` is the unique subgroup with `L <= J_2 <= J` and `[J:J_2] = 2`. The draft's parenthetical does not spell out normality. Fill-in: `J` and `L` are normal in `P` (L2), and the order-2 subgroup of the cyclic group `J/L` is characteristic, so `J_2` is normal in `P`, not only in `N`.

- `C_B(J_2) = IU`. Reverse inclusion is `L <= J_2` and `fixedRestriction`. Forward: `I` is centralized by `J` because `C_P(I) = HJ`. For `u in U\\R`, `z = [u,t]` lies in `R` (L2: `[U:R]=2`) and is central of order 2, so `[u,t^2] = z^2 = 1`. Thus `IU` centralizes `L` and `t^2`, hence `J_2`.
- `C_P(J_2) = UC`. `X <= L <= J_2`, so `C_P(J_2) <= C_P(X) = BC`. `C = Z(J)` centralizes `J_2`, and `BC` is abelian, so `bc` centralizes `J_2` iff `b` does. Thus the centralizer is `IU · C = UC`.
- `U cap C = R`. Clean form, replacing the draft's garbled sentence: `U <= B`, so `U cap C = U cap I = C_U(J)`. Any `tD` generating `N/D` moves every `u in U\\R`, because `D` centralizes `U` and `C_P(N) = Z(N)`, so a fixed `u` would lie in `U cap W = R`. Hence `C_U(J) = R`.
- Weight: `|J_2| = |J|/2 = 2a|X|` and `|UC| = |U||C|/|R| = 2|C|`, so `|J_2||UC| = 4a|X||C| = m`. Therefore `J_2` is in `C(P)`. Also `UC <= X <= N`, so the same weight is the `N`-weight. Since `m(N) = m(P)` already in O4 (L2, before equal weight), `J_2` is in `C(N)`.
- `Z(J_2) = UC` because `U <= B <= X <= J_2` and `C <= X`.

The remark that `L` is not a member is the same computation with `|L| = |J|/4`. Uniqueness of `J_2` between `L` and `J` is the cyclic quotient, not uniqueness among all index-2 subgroups of `J`.

### Lemma H. Statement true; written proof of the second sentence is not a proof.

First sentence, proved as written. `[H:F] = [P:N] = 4`, so `H/F ~= C2^2`. For a line `H_v = F<m_v>`, `C_C(H_v) = IW cap C_C(m_v) = I` because `m_v` moves `w` (L2 injection `z_v`) and `I` centralizes `H`. Then `X <= F <= H_v` gives `C_P(H_v) <= BC`, and `B = Z(H)` centralizes `H_v`, so `C_P(H_v) = B`. Thus `|H_v||B| = m/2`. The remark on `F` is the same: `C_P(F) = BW` and `W cap B = R` (an element of `W cap B` centralizes `H` and `N`, hence `P`), so `|F||BW| = m/2`.

Second sentence. The draft's route "Y <= H_v implies Y <= J by the L2 interval argument, hence Y <= F in case (B)" is not a proof. The author flags this. The citation is the wrong paragraph. Repair, using only accepted facts:

1. If `Y in C(P)` and `Y <= H_v`, then `YN != P`. F16 / H2.1 forces `Y <= N`, so `Y <= H_v cap N = F`.
2. If `X <= Y <= F` and `Y in C(P)`, then `C_P(Y) <= C_P(X) = BC = K_D <= D`. Equal weight gives `w_D(Y) = m(D)`, so `Y in C(D)` and `Y <= H_D = X`.

Thus no member `Y` with `X < Y <= H` is contained in `F` or in any line, so `YF = H`. The "equivalently `C(M)`" clause holds for these `Y`, because `C_P(Y) <= BC <= M` and optima of `M` remain optimal in `P`.

Do not quote the draft's second paragraph as the proof. The repaired statement is safe.

### §4. Transport is not a closure.

Any witness isomorphism `phi: M -> N` sends `H` to `J` and `C(M)` to `C(N)`, because both tops are characteristic. So `H' = phi^{-1}(J_2)` exists in `C(M)`, lies in `H`, and has index 2. It need not be characteristic, and `phi` need not preserve `D` (CONTEXT, Rickard; r6 descent). That does not break existence.

`H'F = H` and `[F : H' cap F] = 2` are true, but not by the sentence the draft writes. An index-2 subgroup of `H` that contained `F` would be a line, and lines are not members (Lemma H, first sentence). So `F` is not contained in `H'`, hence `H'F = H`. The appeal to "Lemma H, because `H' != X`" applies the second sentence outside its hypothesis `X <= Y`. In case (β) that hypothesis is false.

Case (α)/(β) for this particular `H'` is a dichotomy. It is not the same as the Lean predicate `exists Y in C(M), Y <= H, [H:Y] = 2, X <= Y`. Another index-2 member could contain `X` even if this `H'` does not. The table's A-β parenthetical ("for such Y, `H'X = H`") is attached to the negation of the existential and does not make sense. The arithmetic claims inside (α) and (β), taken as statements about this `H'`, are index arithmetic and are fine; `[C_C(H'):I] = 2` is not proved (weight gives `|C_P(H')| = 2|B|`, not the intersection `C_B(H') = I`).

### §5. Case `a = e`. No contradiction, and none is claimed.

Index arithmetic from L2 (1): `a = e` iff `D = FL`, hence `M = HL`, `N = JF`, `P = HJ`, and `P/X ~= H/X x J/X` because `[H,J] <= H cap J = X`.

`I = R` is true but not written out. `Z(M) = C_B(HL) = C_B(L) = IU`, and `Z(M) = U` for `a > 1`, so `I <= U`. With `U cap I = R`, `I = R` and `C_B(L) = U`. Then `[B:U] = 2a`. The direct count `|P||R| = 16a^2|X||I| = m` shows `P in C(P)`, so `H_P = P` in this case. The `HJ_2` weight check is correct: `|HJ_2| = 8a^2|X|`, centralizer `B cap UC = U`, product `m`.

Lemma 4, re-derived: `K = M<t^2>` has index 2, `C_P(K) = U`, and `m >= |K||U|` is `[I:R] >= e/a`, with equality iff `K in C(P)`. Equality also forces `|P||Z(P)| = m`, so `H_P = P`. The draft's statement of Lemma 4 is right. It does not by itself force `I = R` when `a = e`; that uses `M = HL` as above.

The L2 `a = 2` injection cannot run: `|B/U| = 2a >= 8` and `|U/R| = 2`. No false injection is asserted.

### §6. The four predicates do not close anything.

`a | e` because `[D:FL] = e/a` is an index, so `a = e` or `a < e` is exhaustive, and in the second case `e >= 2a >= 8`. The existential versus its negation is exhaustive as logic. None of the four is proved impossible. The draft's own recommendation stands: do not add four Lean leaves. Each is the parent plus a predicate whose attached geometry is not yet a contradiction, and the α/β commentary is not aligned with the existential.

Lemma J uses `B <= X`, so it does not transfer to strict weight. It does transfer to other equal-weight `j = 4` settings with `fixedRestriction`. Lemma H's line exclusion uses `fixedRestriction` and `C_P(X) = BC <= D`, so it is equal-weight specific.

## 4. What is safe to reuse

- `kappa = 1` in equal weight. Delete L4 A1/B1 and Theorem A1.
- Lemma J, with the normality sentence added.
- Lemma H, first sentence as written; second sentence only with the repair in §3.
- The case `a = e` identities in §5, including `I = R`, via the two-line argument above.
- Not safe: unconditional appeal to Lemma H for `H'F = H` when `X` may miss `H'`; the claim `[C_C(H'):I] = 2`; identifying `phi^{-1}(J_2)` with the Lean existential; the A-β parenthetical; `|P| >= 2^17` as a leaf hypothesis.

## 5. Outcome

**Closed sub-branches:** none.

**New open sub-branches to adopt:** none. The four-way table is a valid logical partition and a useless reduction. Leave `leaf_O4_equalMixed` open.
