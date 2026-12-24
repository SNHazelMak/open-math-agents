# Adversarial review: `leaf_O6_plane_s1_strict` (L7 attempt B)

**Verdict: major.** The leaf is not closed, and the one new elimination claimed in §2.1 is not proved. Do not adopt the S2-full extras in §1, §2 and §5. The L6 closures remain in force from `L6/leaf_O6_plane_s1_strict_b_review.md`, not from the uniform re-proof here. A short list of S4b-only and both-row necessary conditions does check out; they close no cell.

## 1. Mechanical screen

`lean/L7/l7_strict_b_id.g` was started under GAP 4.16.1. The only output before the shared-machine window expired was the parse warning the draft already notes:

```
Unbound global variable ... Comm(c,t) in HB
```

`HB` is assigned on the preceding line, so this is a parse-time warning, not a runtime failure. The script had not printed `identity tests ...` when this review was written (other GAP jobs were saturating the machine). The draft itself marks the run PENDING. No assertion failure was observed, and none is inferred.

The two displayed identities are standard once their hypotheses are granted: `C` abelian and normal, `[c,t]` centralizes `B`, and `[C,B]` is centralized by `C` and by `D`. They were re-checked by hand. A passing screen would not repair Lemma B in S2-full, because that proof uses `[c,t] \in H`, which is not established there.

No do-not-cite item from `aletheia/CONTEXT.md` is used. L5 §§1–5.6 and L6_b §§2–4, §6 are the accepted inputs the draft names. F13 is mentioned only as an unproved route in §3. The sentence “N = HF” is not an L6 fact: neither L6 draft contains it.

## 2. The false identification `N = HF`

In both full rows, `F = H_M \cap D \le D`, `L = H \cap D` and `j = [H:L]`, with `H = C_P(B) = H_N \le N` and `[N:D] = 4` (accepted L5/L6 notation).

- If `j = 4`, then `[HD:D] = 4`, so `HD = N`. With `D = FL` and `L \le H`, one gets `N = HF`. This half is true.
- If `j = 2`, then `H` contains no odd element (otherwise `[H:L] \ge 4`). So `H \le D\langle t^2\rangle` and `HF \le HD` has index `2` in `N`. The odd generator `t` does not lie in `HF`. **`N = HF` is false in S2-full.**

The parenthetical reason “`j=2` and `N=HF`” is therefore wrong. The conclusion `H \le D\langle t^2\rangle` is true from `j=2` alone, and with `[u,t^2] = z^2 = 1` it does show that `H` centralizes `U` in S2-full. That subclaim is not the problem.

## 3. Lemma A — only the S4b half of `[C,P] \le T_0`

`[C,H] \le T_0` is the right calculation when `H` centralizes the values `[C,B]`. That holds in S2-full because `H` centralizes `U = I`, and in S4b-full because `I = R \le Z(P)`. The draft’s phrase “`H` centralizes `U` as just shown” is not proved for S4b-full; replace it by centrality of `R`. With that one-line repair, `[C,H] \le T_0` is valid in both rows.

Extending to `[C,N] \le T_0` uses `N = HF` and `[C,F] = 1`. This is valid for S4b-full only. In S2-full, `t \notin HF`, and L5 already gives only `[C,M] \le T_0`. The odd commutators `[C,t]` are exactly what L6_b §4 had to force by a `k=4` case analysis. They are not an input.

Thus **`[C,P] \le T_0` is proved for S4b-full and not for S2-full.** Since `P = CN`, the S4b conclusion does give `CH/H` central in `P/H`.

The symmetric half **`[B,H_M] \le B_0` is valid in both full rows.** `H_M` centralizes `C`, hence `I`; `B` centralizes `I` (S2: `B` is even, so centralizes `U`; S4b: `I = R`). The same expansion used for `[C,H]` puts `[B,H_M]` in `C_B(C) = B_0`. It does not use `N = HF`.

## 4. Lemma B and the claimed elimination

Lemma B assumes `\gamma = [c,t] \in T_0 \le H`. That is the unproved S2 half of Lemma A. Without it, `\gamma` need not centralize `b^t`, and the reduction `[c,b^t] = [c,b]^t` is not justified. The later appeal to L5 §2(1) never starts. **`[C,B] \le R` is not proved in S2-full.** (In S4b-full it is immediate from `I = R`, as the draft says.)

L6_b §4 (3) needs both `[C,B] \le R` and `[C,N] \le H`. Neither is available in S2-full. Therefore §2.1 does **not** show that `V_M = T_0` is impossible for every `k` in S2-full, and it does not re-prove the L6 closure `k = 4`. The L6_b proof of that single cell remains the proof of record.

S4b-full already had `V_M < T_0` from L6_b §4, using `N = DH` and `[C,D] \le T_0`. Nothing new is closed there.

`[T_0:U] \ge 8` is not a new bound. In S2-full, `[T_0:U] = k \ge 8` is the L6 residual. In S4b-full, `[T_0:U] = k/2` and `k \ge 16` already give the same inequality. The derivation “`\Lambda \le V_M < T_0` and `[\Lambda:U] \ge 4`” is unproved in S2-full, because `V_M < T_0` is unproved there.

§3’s reduction at `[T_0:U] = 8` (so `V_M = \Lambda`, `[\Lambda:U] = 4`) is a valid description of the minimal S4b cell, where `V_M < T_0` is known, and the draft correctly finds no contradiction. It is not a valid reduction of S2-full `k = 8`: `V_M = T_0` is still open there.

## 5. What is actually proved

These do not depend on Lemma B.

**Both full rows.**

- `M = H_M L` and `[M:H_M] = 4a/j` (L5 indices: `[H_M:F] = 4 = [M:D]`). Hence `[M : H_M B_D] = 2k/j`, using the accepted equality `[B_D:B_0] = 2a/k`.
- `[N:H] = [M:H_M]`, so `[N:HT] = 4k/j`. This does not need `N = HF`.
- `T \le F` and `B_D \le L`, because `C` and `B` are abelian. The draft’s commutator justification is unnecessary, but the inclusions are true.
- `B^2 \le B_0`. L5 gives `[C,B] \le I` elementary, and `B` centralizes `I`, so `[b^2,c] = [b,c]^2 = 1`.
- **(2.5).** `(H_M B, T_0)` is optimal and `C_P(T_0) = H_M B` (L5 §5). For `S \le T_0`, `[C_P(S):H_M B] \le [T_0:S]`. Since `\Lambda \le V_M`, one has `E_M \le C_M(\Lambda)`, and L6 already has `H_M B_D \le E_M`. Thus `[E_M : H_M B_D] \le [T_0:\Lambda]`. Combined with `[T_0:U] = 2k/j` and `[\Lambda:U] \ge 4` (binary layer closed; `\Lambda/U` noncyclic),
  `[M:E_M] \ge [\Lambda:U] \ge 4`.

**S4b-full only** (`N = HF` is available here).

- `[C,P] \le T_0 \le H`, so `CH/H` is central in `P/H` and `P/H = (CH/H) \cdot Q_N`.
- `[B,t] \le B_0`, without using `[c,t] \in H`. For `[c,b] \in R` the conjugation identity gives `[c,b^t] = [c,b]`, while `b^t = b[b,t]` and `N' \le D` put `[b,t] \in B_D`. Bilinearity into the central group `R` forces `[b,t]` to centralize `C`. With `[B,H_M] \le B_0` and `L` centralizing `B`, **`[B,P] \le B_0`**.
- `T \le E_N` and `Q_N \cong F/X` (order `a`). The second isomorphism is **false for `j = 2`**: there `[N:H] = 2a` while `[F:X] = a`.
- `Z_N^0 \le R`. Every class in `E_N/H` has a representative in `F`, its `B`-commutator lands in `W \cap B_0 \le W \cap H_M = R`.
- `e_N = 2e_M \ge 4`, where `e_M = [E_M:H_M B_D] \ge 2` by the already accepted inequality `V_M < T_0`, and `e_N = [E_N:HT]`. Functor orders give `[E_N:H] = e_M \cdot (2a/k)`, and `[T:T_0] = a/k`.

Do **not** copy these five bullets onto S2-full.

## 6. Disposition

No new cell is empty. Keep the L6 residual rows exactly, plus only the proved sharpenings above.

* **S2-full:** `j=2`, `n=1`, `I=U`, `8 \le k \le a`. Also `[M:E_M] \ge [\Lambda:U] \ge 4`, `B^2 \le B_0`, `[B,H_M] \le B_0`. Not proved, do not cite: `[C,B] \le R`, `[C,P] \le T_0`, `[B,t] \le B_0`, `[B,P] \le B_0`, `V_M < T_0`, `Z_N^0 \le R`, `e_N = 2e_M`, `Q_N \cong F/X`, `N = HF`.
* **S4b-full:** `j=4`, `n=1`, `I=R`, `16 \le k \le a`, `V_M < T_0`, together with the S4b bullets in §5. First open sub-cell remains `[T_0:U] = 8`.
* **S2-partial** and **S4b-partial:** unchanged from L6_b §6.

Previously closed, and not re-opened: S4a; `[\Lambda:U] = 2` in all four rows; the `[M:C] = 8` self-centralizing slice; S2-full `k=4`; S4b-full `k=8`. Their proofs are the L5 and L6_b proofs, not §2.1 of this draft.
