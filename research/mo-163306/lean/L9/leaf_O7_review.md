# L9 adversarial review: `leaf_O7`

**Verdict: no_proof.** The draft correctly reports zero closures. Lemma T is valid for a fixed subgroup, but T1 confuses two distinct CD bottoms and reverses the logic of descent. T2's proposed inequality after transport is false. The positive-commutator comparison, correctly formulated, was already in L5 §7 and L7 §7. No new split or contradiction follows.

## 1. Mechanical screen

- Reran `lean/L9/leaf_O7_transfer.g` in GAP 4.16.1 from `research/mo-163306`: **28,890 configurations, zero failures**, exit code 0. The cumulative counts 62 and 1,729 at orders 16 and 32 match the saved output. Both runs hit the 400-second CPU cap at order 64, hence different prefix lengths (33,308 cumulatively in the saved run).
- Contrary to §4's “all” wording, the script skips trivial $C$ and takes **one** eligible $k$ per $(P,N,C)$, not every lift. It compares iterates 1–4, fixed-point layers 1–2 and the commutators of two fixed subgroups, not any CD-bottom rule on varying inputs. The function `socle` tests iterated centralization, not the order-two condition for an ordinary module socle. For example, GAP gave fixed subgroup order 4 versus socle order 2 for the central $C_4$ factor of $P=D_8\times C_4$, $N=Z(P)$.
- Independent GAP control: for all nonabelian $P$ of orders 16 and 32, all normal $N$ with Klein quotient, all nontrivial normal $C\le N$ and **every** eligible $k$, compared the images on $C$ of $N,G$, their Frattini groups and their derived groups (multiply each by $C_P(C)$). All 576 and 29,800 configurations passed, including 4,032 nontrivial actions at order 32.
- Independently computed CD tops by enumerating all subgroups in all 70 groups $M$ of orders 8, 16, 32. All 376 elements outside the top passed the strict fixed-index test. For 1,130 normal $D$ with $DK=M$, the action kernel, fixed subgroup, exponent bound with $2[K:Z(M)]$, and T2's replacement of $M$ by $D$ after the first commutator passed (degrees 2–5). These are local checks, not witnesses.

**Countercontrol to T1.** Take $N=\langle a,b,w\rangle\simeq C_2^3$, $C=\langle a,b\rangle$, and $P=N\rtimes\langle k,l\rangle$ where the Klein group fixes $C$ pointwise and sends $w$ to $wa,wb$ respectively. GAP enumeration of all CD weights gave $K_N=N$ and $K_G=C$ on **each** of the three lines $G\simeq D_8\times C_2$. All $L\le C$ passed T(c). But each of
$C_{K_X}(X)$, $C_{K_X}(\Phi(X))$ and $C_{K_X}(X')$ has order **8** at $N$ and **4** at every $G$. This tests the implication from Common and T, not the entire witness hypothesis.

## 2. Scope, citations and carried repairs

`Skeleton.lean:22155–22158` asks for `False` from `Branch 1 1`, `b = 2`, `Common`, `s = 1`; `Branch` includes minimality through `Safe`. `Common` (line 2779) compares only the three overgroups. The setup in §§1–2 matches `L7/leaf_O7_draft.md` §1 and the reviewed L2 and L5 reductions. In II, $K=K_M$, $J=H_N$ and $C=K_{G_v}$; $C$ is normal by characteristicity in a normal line. A lift $k_v\in K$ centralizes $C$, so lies in $H_{G_v}=C_{G_v}(C)$; its intersection with $N$ is $J$. Thus the asserted top and quotient descriptions hold in both II rows.

The L7 §B repairs are correctly summarized, not new proofs. In §4b, $a^t\in aU$ makes the image plane invariant, so $z=p_*^{-1}p_*^t$ belongs to its intersection $\langle c\rangle$ with $R$. Thus $c=z$, $f(z)=l$, $f(l)=z$, and $l\in f(Z)$ would imply $z\in Z$. Detection of $l$ uses L7's distinct-image pair $x,xu$; it does not follow just from the swap. In §4d the optimizing pair $(N_2,S)$ forces $Z(N_2)=S$; zero restriction would put the representative in $Z(D)-S$, forcing commutator $z$ with the exterior point of different colour. In §4e transport puts $u=f(x)$ in the triple block and $B(D)=S$ accounts for the involutions. The §4f colour count, commuting generators after $w$ centralizes the layer, independence by distinct nonzero restricted images, and $\eta=0$ when $Y=Z$ and $c\notin Z$ agree with the L7 review. None meets a residual cell.

`aletheia/CONTEXT.md` supports Case 2, Lemma A, round 2 Lemma 10 (descent), the minimum-witness restrictions and the c4 CD and common-centre inputs. No prohibited item was used. The detailed O7 reductions and Lemma X are **not** proved in CONTEXT itself: the former are reviewed in the cited Lean rounds; for X the actual sources are `L6/xcut_draft.md` §1 and `L6/xcut_review.md` §2, also listed in `L9_hints.md` T5, not “CASETREE T5”. L7's referee explicitly treated §5a as plausibility only; the residual table's reference to it should not be counted as a verified closure.

## 3. Audit of §3

**Lemma T (lines 74–105): valid.** Conjugation on $C$ has the same image for $N$ and $G_v=N\langle k\rangle$, since $k$ acts trivially. Thus $[L,G_v]=[L,N]$ for every fixed $L\le C$, without any extra invariance assumption. Iteration stays in $C$ and the same actions induce the same fixed layers on successive quotients. For genuine abelian-group socles take the order-two part at each stage; the equality still holds. The proof's two exponents suffice here by index two; use arbitrary integer exponents for the abstract lemma. T(c) by itself does not replace an input defined using $N$ by one defined using $G_v$.

**T1 (lines 107–116): two errors, not merely an unchecked hypothesis.**

1. Already by §1, $K_N=C\times\langle w\rangle$ and $[K_N:C]=2$. Common does not make $K_N=C$. In particular $w$ is in the first fixed layer of $K_N$ and cannot be in any layer of $C$. The countercontrol above illustrates the same failure for raw centralizers.
2. For any intrinsic rule, $f(\rho(M))=\rho(N)$ by definition (`Skeleton.lean:199–201`). Consequently $\rho(M)=f^{-1}(\rho(N))$ **always**. When $1\ne\rho(N)=\rho(G_v)$ for every line, descent (`Skeleton.lean:261–266`) instead forbids $\rho(M)=\rho(N)$ **as subgroups of $P$**. Equality there would give a common normal subgroup inside $D$ and a smaller witness. The nontriviality qualification is essential.

**T2 (lines 118–128): structural part valid, conclusion wrong as written.** In IIa, $T=C_0=K\cap C$; $[C,N]\le C\cap P'\le C\cap D=T$ by normality and the abelian quotient. Likewise $[K,P]\le T$. Since $K$ is abelian and $M=DK$, all subsequent differences on subgroups of $K$ can be taken with $D$. The iterates are $D$-stable and the final nontrivial terms centralize their respective acting groups.

For $\theta_m(X)=[K_X,{}_m X]$, $m\ge1$, the extra central factor $\langle w\rangle$ disappears on the first commutator, so $\theta_m(N)=[C,{}_m N]=\theta_m(G_v)$ by T. This rule is intrinsic. Thus the last nonzero terms have the same degree and **agree under transport**, but must be distinct inside $P$ by descent. This is exactly the L7 §7 comparison, not a new obstruction.

**T3 (lines 130–132): clarify the input.** Take $s_0\in D$ with $f(w)\in s_0 C$, possible since $f(w)$ is an involution in $N$ and $C$ projects onto the even line. Then $T=C_K(w)$ since $C_M(w)=D$, and $f(T)=C_{K_N}(f(w))=C_C(s_0)W$ since $C$ is abelian and $W$ central in $N$. For $A=\Phi$ or derived subgroup, the action images of $A(N)$ and $A(G_v)$ on $C$ coincide because both operations commute with surjections of finite 2-groups. Thus $C_C(A(N))=C_C(A(G_v))$ with **fixed** $C$. On intrinsic bottoms the $N$-side again has the extra $\langle w\rangle$ factor; taking a further commutator with the acting group removes it. No contradiction results.

**Lemma X (lines 133–136): valid bound.** The action kernel on $K$ in $D$ is $D\cap C_M(K)=F$. For $d\notin F$ in $D$, the commuting pair $(H\langle d\rangle,C_K(d))$ has strictly suboptimal weight since its first member exceeds the greatest CD member $H$. Thus $[K:C_K(d)]>[H\langle d\rangle:H]\ge2$, hence at least four. Also $C_K(D)=Z(M)=U$ by $M=DK$, abelian $K$ and the reviewed elementary-centre conclusion. Lemma X gives $\exp(D/F)^2\le2[K:U]=8b_0$. This is only a necessary bound. Lines 138–143 misstate both dimensions: $K/T\simeq C_2^2$ has dimension **2**, $C/C_0$ dimension **1**, and $b_0=[T:U]$ is an index. No module existence or compatibility theorem follows.

## 4. Disposition

As in `CASETREE.md:568`, **O7.I.in.large**, **O7.I.out.large**, **O7.IIa.larger** and **O7.IIb-3** all remain open. Neither Case I row is attacked; the corrected II comparisons and exponent bound eliminate neither II row. No Lean change is justified.
