# L5 review — `leaf_O6_plane_s1_strict` (adversarial verifier)

Draft: `lean/L5/leaf_O6_plane_s1_strict_draft.md`. The draft was 38,575 bytes and last modified at 13:17:47. SHA-256 prefix 6A854CD5.

**Verdict: ACCEPT.** The draft's only claimed closure is sub-branch **S4a** (j=4, [B:I]=4), and that closure is fully proved. All the other statements are presented as necessary conditions or bounds, not closures, and every one I checked is correct. These are:

* the order bound |P| ≥ 32768;
* the bound |P| ≥ 65536 for elementary C with |Q_M|=8;
* the index-eight restriction;
* the class-three condition and the square profiles.

The leaf's Lean `sorry` is **not** removed. The residual cells S2-full, S2-partial, S4b-full and S4b-partial remain open with the sharpened conditions listed in §6 of the draft.

## 1. Mechanical screen

* I ran `lean/L5/o6strict_check.g` under GAP 4.16.1 with `gap -q -b`. Its output is saved in `lean/L5/review_o6strict_check.out`.
* Every `AssertO6` passed and the run exited with code 0.
* The printed counts match the draft's §7 exactly:
  * small tests `[440, 12, 146, 111, 800, 100, 44, 36, 220, 68]`;
  * the four §4.3 controls: derived-mod-centre indices (4,2,4), (4,4,2), (4,2,2) and (4,4,4), the last with power centralizers (32,16,16);
  * the cyclic-action control: third-power orders (1,2,2);
  * the central-action plane: quotient 8, 4 operators, image rank 4;
  * the square cut: |N|=1024, image order 4 on both B_D and B;
  * non-elementary tests `[6089, 229952, 9120, 4832]`.
* The script also covers the main identities checked by hand below:
  * the §2(1) fixed index;
  * the CD dualities C_P(I)=H_M H and C_P(T_0)=H_M B;
  * [c,b²]=[c²,b] in the form "small power image";
  * h=[t,d], [t²,d]=h²[h,t], [t²,d]²=h⁴ and h⁴=[h,d]⁻² whenever d² centralises t modulo W.
* As the draft itself says, these are local identity tests, not a search for witnesses.

## 2. Citation audit

The draft relies only on the following:

* CONTEXT/CASETREE facts F10 (U, W ≤ D), F13 (descent by a common nontrivial intrinsic subgroup) and F15 (the CD lattice / Isaacs).
* The reviewed L3 O6 reductions in §1 and §8: m(P)=m(M)=m(N)=m(G_i), C_P(C)=H_M, C_P(B)=H, B=B_iW, H_i∩N=H, and the λ_i/z_i plane Z with [B,y]=Z.
* The repaired L4b review index [B:I]=[C:I]=4[T:I].

None of these is on a do-not-cite list. I checked specifically that the draft does not use any of the following:

* c4/test2 CJ1, the c4 H2.10 closing remark, c3 H8.4, c3 C8 or c1 H4.3/H1.4;
* the r12 steps or the class-3 part of r8 Thm 21;
* the L4b "repaired L4" steps 4/7 or its transfer paragraph;
* lift-independence of raw squares (the s_i in §5.2 are defined only for the chosen lifts).

The draft's §5 short proof of Df(D)=N (L4b N3) is self-contained and correct.

## 3. Step-by-step

| Section | Claim | Status |
|---|---|---|
| §1 | S4a closure | **Correct** (see §4 below) |
| §1 (1) | Z(M)=U, Z(N)=W, Z(P)=Z(G_i)=R | correct |
| §1 (2) | \|R\| ≥ 8, and W∩B²[B,N] strictly contains Z | correct |
| §2(1) | [C:C_C(g)] ≥ 4 for g ∈ M−H_M | correct |
| §2(2) | E_0 D ≠ M | correct (E_0² ≤ U uses (1)) |
| §2(3) | Δ is normal and Δ ≤ T | correct |
| §2.1 | \|L_M^0\| ≥ 4 and \|Z_0\| ≥ 8; small-socle obstruction gives \|R\| ≥ 16; Λ/U noncyclic ⇒ \|C\| ≥ 512; for elementary C, \|Q_M\| ≥ 8, with equality only for C4×C2 and [C:U] ≥ 16 | correct |
| §3 | cyclic Λ/U (or Δ/U) of order ≥ 4 is excluded | correct |
| §4, §4.1–4.3 | [Δ:U] ≤ 2 is excluded | correct ("only t² relevant" holds because Φ(N)∩D ≤ Φ(P)∩M ≤ H_M) |
| §5 | CD pairs (X,CB), (H_M H, I), (H_M B, T_0) and their indices; U ≤ T_0; U ≤ I when j=2; U∩I=R when j=4 | correct |
| §5 (5) | full product: I=U or R; T_0/U noncyclic; [T_0:U]=2k/j ≥ 4 | correct |
| §5 | partial product; (6); Df(D)=N | correct |
| §5.1 (7), (8) | [T,P] ≤ R; class exactly 3 | correct |
| §5.2 (9)–(11) | binary square profiles | correct |
| §5.3 (12), (13) | elementary C with \|Q_M\|=8: H_M=C impossible, so \|P\| ≥ 65536 | correct |
| §5.4 | [Λ:U]=2 ⇒ \|P\| ≥ 32768 | correct |
| §5.5 | Λ/U noncyclic ⇒ \|P\| ≥ 32768 | correct (details below) |
| §5.6 | index eight | correct (details below) |
| §6 | residual table and its exhaustiveness | correct |

### §5.5 in detail

**Setup (14).** The draft uses |P| = 4|C|[H_M:C]|Q_M|, where [C:T]=[M:D]=4. Since |C| ≥ 512 and |Q_M| ≥ 8 (because L^0 < Q_M by §2(2)), |P| ≥ 16384, and equality forces every entry of (14). The remaining entries of (14) follow:

* [Λ:U]=8 would mean Λ=T with |U|=16, contradicting §2.1. So [Λ:U]=4 and [T:Λ] ≤ 2.
* |Z(Q_M)| ≥ 4 inside a group of order 8, so Q_M is abelian, and so is Q_N.

**[C,N] ≤ I.** Since N/B is abelian and [H_i,N] ≤ H=B, we have [P,N] ≤ B, so [C,N] ≤ I.

**B_D/I embeds in L_M^0.** Take b ∈ B_D and c ∈ C. Then [c,b] lies in I, and b fixes I. Because b fixes [C,D] ≤ I, we have [c^d,b] = [c,b][[c,d],b] = [c,b] and [c,b]^d = [c^d, b[b,d]] = [c^d,b]. So the values [c,b] are fixed by D and by C, hence lie in Z(M)=U. The map is injective because B_D∩C=I. Since [B_D:I]=2[T:I] and |L^0|=4, this gives [T:I] ≤ 2.

**B² ≤ I, C² ≤ I and Δ ≤ I.**

* For c ∈ C and b ∈ B, [c,b²] = [c,b]² = [c²,b].
* Hence c ↦ [c,b²] factors through squaring into T/I, which has order at most 2.
* So b² ∈ D has fixed index at most 2, and §2(1) gives b² ∈ H_M ∩ B = I.
* By symmetry c² centralises B, so c² ∈ B∩C = I.
* Together with U ≤ I (j=2) and [C,N] ≤ I, this gives Δ ≤ I.

**Case [T:I]=2.** Here B_D induces all of L^0 and fixes Δ, so the small-socle obstruction gives |U| ≥ 32. Then [T:U] ≤ 4, so Λ=T, which contradicts Λ ≤ Δ ≤ I < T. Correct.

**Case T=I.** Then B_D=I⟨w⟩. The subgroup F_* is intrinsic, and F_*(G_i)=F_*(N) because B=B_iW and H_i centralises [B,N] ≤ B_i. F_*(M) is nontrivial by §2(2). The three subcases:

* **Q_0=L^0.** The fixed part of B_D under D is (I∩U)⟨w⟩, so [B,N] ≤ UW is elementary. This gives [B,g²] ≤ ⟨z⟩, so g² ∈ H by §2(1), which holds for N via the kernel isomorphism. Then (g−1)² = g²−1 − 2(g−1) = 0, so F_*(N)=1, a contradiction. Correct.
* **Q_0 cyclic.** Q_M/⟨wC⟩ ≅ D/B_D ≅ Q_0 is cyclic, so wC is not the square involution of C4×C2. But f(w) ∈ DB−B, so f(w)B is the involution of the cyclic group Q_0, which is a square. This contradicts the induced isomorphism Q_M ≅ Q_N. Correct.
* **Q_0 elementary, Q_0 ≠ L^0.** This case is vacuous when Q_N ≅ C4×C2, because then L^0 = Ω1(Q_N). When Q_N is elementary of order 8, the computation is correct:
  * F_*(N) = [B,d]²[B,d,d].
  * The generators coming from B_D=I⟨w⟩ lie in F_*(M).
  * For t² ∈ B−B_D with h=[t,d] ∈ B_D, we have [t²,d] = h²[h,t], [t²,d]² = h⁴ and [[t²,d],d] = [h,d]² ∈ [I,d]².
  * From d² ∈ B we get [t,d²] = h²[h,d] ∈ W, hence h⁴ = [h,d]⁻² ∈ [I,d]².
  * So F_*(N) ≤ F_*(M), with equal orders, which is a nontrivial common descent (F13).

### §5.6 in detail

If [M:C]=8, then |Q_M| ≥ 8 forces H_M=C, |Q_M|=8 and |L^0|=4. The §5.5 steps through [T:I] ≤ 2 and Δ ≤ I, and the three T=I contradictions, never use the size of C or whether C is elementary. So [T:I]=2, which gives |U| ≥ 32 and therefore |C| ≥ 32·4·2·4 = 1024. The subgroups come out as F=T, L=B_D, X=T_0=I, with n=2, k=1 and a=2. This is the S2-partial row, and elementary C is excluded there by §5.3. Correct.

## 4. The S4a closure

* T=C∩D, and I=B∩C ≤ T because B ≤ N and C∩N ≤ D. So [B:I] = [C:I] = 4[T:I] (L4b repair).
* With j=4, H contains an element h mapping to a generator of N/D.
* For u ∈ U−R, the map g ↦ [u,g] is a homomorphism P → R with kernel M, so h moves u.
* H centralises B, so u ∉ B.
* But u ∈ Z(M) ≤ C (centre inside the kernel) and u ∈ D (F10). So u ∈ T−I, which gives [T:I] ≥ 2 and [B:I] ≥ 8.
* Hence S4a is empty. **Closed.**

## 5. Residual (open) sub-branches

Every open row retains all of the following:

* the original hypotheses;
* the L4b residual C²=1 or C² ⊄ B²;
* (1), (2) and (6);
* Df(D)=N;
* exterior involutions;
* no elementary complement;
* |Ω1 Z(Q_M)| ≥ 4;
* |P| ≥ 32768 (and ≥ 65536 for elementary C with |Q_M|=8);
* Δ/U noncyclic.

If [Λ:U]=2, the row additionally needs class exactly three and one of the profiles (9)–(11).

| Cell | Conditions | Status |
|---|---|---|
| S4a | j=4, [B:I]=4 | **closed** |
| S2-full | j=2, n=1, I=U, T_0/U noncyclic, 4 ≤ k ≤ a | open |
| S2-partial | j=2, n ≥ 2, U ≤ I, 1 ≤ k ≤ a (the only cell possible at [M:C]=8) | open |
| S4b-full | j=4, n=1, I=R, T_0/U noncyclic, 8 ≤ k ≤ a | open |
| S4b-partial | j=4, n ≥ 2, U∩I=R, 2 ≤ k ≤ a | open |

The split is exhaustive: [B:I]=4a, I ≤ T_0 ≤ T, j ∈ {2,4}, and all indices are powers of two.

## 6. Status

The S4a closure is accepted. The leaf stays OPEN in Lean: it now has four residual cells and the order floor |P| ≥ 32768.
