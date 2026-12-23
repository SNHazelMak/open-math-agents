# Review of leaf_O4_draft.md (leaf O4: (r,d)=(1,1), b=1, H_M N=P, s=1)

**Verdict: ACCEPT, as a split.** The draft does not claim to close O4. It claims to close several sub-branches and leaves four residual sub-branches open. Every closure it claims is proved.

## 1. Mechanical screen
- I ran `lean/L2/leaf_O4_check.g` from `research/mo-163306` with GAP 4.16.1. It exited with code 0 and no assertion failures. Its output matches the draft's numbers exactly:
  - index-two tops `[7,1]`
  - CD joins `[154,380,129,1]`
  - centre powers `[3,72,1]`
  - order drop `[6072,6072,752]`
  - triple ranks `[1024,[0,2,2,2],4]`, `[1024,[0,2,3,4],2]`, `[1024,[0,2,3,4],2]`
- Independent test of identity (4), gamma_3(<N,b>) = gamma_3(N)[b,N,N]. I took every non-abelian P of order 16, 32 or 64, every maximal N, every abelian normal A not inside N, and up to 3 elements b in A∖N. That is 169190 instances, with 0 failures.

## 2. Citation audit
| Cited fact | Source | Status |
|---|---|---|
| H2.1, H2.2, H2.3 | cosci/c4/test1 | accepted (H2.3 minor) |
| H2.4–5 (strict weight m(P)=4m(D), minimum witness, b=1, s=1) | c4 referee | accepted |
| H4.4, class(N) ≥ 3 | c1 | accepted (minor) |
| H8.3, Z_2(P) ≤ K∩N | c3/test3 referee | accepted |
| Lemma A, F7–F11, descent F13 | CONTEXT / CASETREE | proved / CLOSED-VERIFIED |

No do-not-cite item is used: none of H8.4, C8, CJ1, H4.3, H1.4 or the r12 lemmas.

## 3. Step-by-step check

### Setup
- Relations (1) all check: q=[H:X]=[J:X]=[B:I]=[C:I]=4a, [L:X]=4a/j, [D:FL]=ej/(4a).
- The standing facts also check: C_P(B)=H, C_P(C)=J, the index-≥4 fixed subgroups, and the z_v injection.
- Each descent rule used (Z(Y)², 2^{h−1}-th powers of the centres, γ3(H_Y), A_Y, γ3, γ4) is nontrivial and lies inside D.

### Equal weight
- X=H_D and BC=K_D. When q=4, j=2.
- (2) is correct.
- The case q=4, D=L is excluded: θB≤I and C=IZ_1, and z ∈ 2I∩2Z_1=2Z_0 is a contradiction.
- The join lemma is correct. C(M)-members inside D lie in C(D) because C_M(Y) ≤ C_M(H_D)=K_D. See minor gap (c).
- The case a=2, j=4 is excluded for every e: J_2 covers X and the fixed subgroup on B is IU, which gives the injectivity contradiction.
- e=1 forces j=4, a=1, q=4, while q=4 forces j=2. So e=1 is impossible. See minor gap (b).

### Strict weight
- e=2: γ3 coincides along H, D, M, N, J. Descent applies if γ3 is nontrivial. If it is trivial, class ≤2 contradicts H4.4.
- General D=FL: Z(D)=IUW, Z(M)=U, Z(N)=W, and I=U (j=2) or I=R (j=4). Correct.
- e=4, j=2: the a=1 elementary case (order drop), the a=1 cyclic case ([[c,b],d]=[[c,d],b]) and the a=2 case (T elementary, ℓ²∈X) all reach a contradiction.
- j=4, a=2 is excluded via t²=cx and |(c−1)B|=4.
- j=4 with D=FL forces [B∩J:I] ≥ 4, by H8.3.
- e=4, j=4 forces a=4, I=R=Z(P).
  - η=1 is excluded via (4) and descent.
  - η=0 gives γ3(G_v)=Y_*<z> with z∉Y_* and γ4=1.
  - Scalar triple-rank invariant: class 3 with central elementary γ3 gives an alternating trilinear form on G/Φ(G). The v0 direction has strictly more rank-≤2 functionals than the ν=1 directions. So v0 is not equivalent to them, which is a contradiction.
  - The GAP rank controls agree.

## 4. Minor presentational gaps (not errors)
- (a) The draft never states that Y_* is elementary. It follows from Y_* ≤ Z(P)=R, by the general calculation.
- (b) The equal-weight e=1 exclusion is only implicit.
- (c) The wording "Q* contains odd" is loose. The intended conclusion holds because an odd element of Q moves u.
- (d) Evaluating [b,N,N] on generators uses conjugation-stable bounds. This is fine, since products of three differences vanish. The independent GAP test above also confirms (4).

## 5. Outcome
**Closed:**
1. Equal weight, e≤2.
2. Equal weight, a=2, j=4, for every e.
3. Strict weight, e=2.
4. Strict weight, e=4 (j=2 with a∈{1,2}; j=4 with a=4).
5. Strict weight, j=4 ⇒ a≥4.

**Restriction (not a closure):** strict weight, j=4, D=FL ⇒ [B∩J:I] ≥ 4.

**New open sub-branches:**
- Equal weight, e≥4, j=2, a≥1. (2) holds when a>1.
- Equal weight, e≥4, j=4, a≥4. (2) holds.
- Strict weight, e≥8, j=2, 1≤a≤e/2.
- Strict weight, e≥8, j=4, 4≤a≤e.
