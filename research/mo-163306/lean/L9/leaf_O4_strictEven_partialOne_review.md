# L9 adversarial review: `leaf_O4_strictEven_partialOne` (draft `leaf_O4_strictEven_partialOne_draft.md`)

## Verdict

**accept: the two claimed sub-branch closures only.** The leaf itself is **not** closed, and the draft says so: "Partial ... This does not close the Lean leaf". The skeleton `sorry` must stay, and no Lean change is warranted.

| Residual cell (L7b §14) | Draft claim | Review |
|---|---|---|
| `aOne_alpha_eps1_elem` | Closed (§§2–4) | **Verified closed** |
| `aLarge_n2_derived2` | Closed (§6) | **Verified closed** |
| `aOne_alpha_eps0_elem` | Open | Open (§§5, 5a, 5b, 7e are partial reductions only) |
| `aLarge_nMore_tight` | Open | Open (§§7a, 7c, 7e, 7f are partial) |
| `aLarge_nMore_slack` | Open | Open (§§7a, 7e, 7f are partial) |

For the original L7 labels:

* `aOne_alpha_eps1_Qnoncyclic` closes, by L7b together with §§2–4.
* `aOne_beta_Qnoncyclic` was already closed by L7b.
* `aOne_alpha_eps0_Qnoncyclic` reduces to the eps0_elem cell.
* `aLarge_Q_noncyclic` reduces, by L7b together with §6, to the tight and slack cells.

For the L9 decider metric, this is **not** a whole-leaf closure.

## 1. Mechanical screen

Every script was run locally with GAP 4.16.1 (`gap -q`, stdin `/dev/null`). None raised an `Error` (the scripts' built-in assertions include "central line", "adjusted square", "normal jump" and "odd square"), and each finished in under 10 minutes. The longest was `_shift.g` at about 7m17s, because its `L9RankDrop` loop has no time cap.

| Script | Reproduced output | Draft §8 | Status |
|---|---|---|---|
| `.g` | packet models [126, 18, 54, 54]; restriction [35520, 288, 130]; chains [864, 2048, 15809, 15020] | 126 models, 54 with exterior target, 35,520 restrictions, 130 rich, 864 endomorphisms, 2,048 stages, 15,809 active characters | exact match |
| `_truncate.g` | 54 groups; cutoffs [498, 161] | 54, 498, 161 | exact match |
| `_two.g` | [44, 560, 70, 252, 380]; pairing [114, 18, 96, 672] | 44, 560, 70, 252, 380; 114 models (96 outside) | exact match |
| `_half.g` | 6 pairs; half [83, 0, 398, 392, 760]; Frattini [648, 2296, 4472, 2176] | 6 pairs; no small-group pairs; 326 tight, 616 restrictions, 4,472 Frattini | match (time-capped counts vary; 0 pairs and 4,472 agree) |
| `_family.g` | [6, 100, 34, 55, 45, 49, 107, 22, 22]; boundary [6, 12, 6]; saturation e.g. [3720, 263, 10458, 10195, 49, 115] | identical first two lines; saturation 4,398 / 12,648 / 50 / 116 | match (saturation is time-capped; two reruns gave 49 absorptions and 109–115 growth) |
| `_shift.g` | [22097, 6816, 8708, 56, ...]; fixed-space jump [6177, 4365, 185272, 50384] | 29,794 / 7,080 / 13,964 / 56 / 16,300; 6,177 / 4,365 / 50,384 of 185,272 | match (first loop time-capped, 56 nonnormal agrees; the rank-drop line matches exactly) |

Notes on running the scripts:

* My first parallel background-job run lost trailing lines for `_truncate.g`, `_half.g` and `_shift.g`, and produced no output for `.g`. Foreground reruns gave the complete outputs above, so this was an artifact of my harness, not of the scripts.
* As the draft itself states, these are ingredient screens, not witnesses. None of them is load-bearing for the closures.

**Hand test of §2 on small configurations.** The `.g` packet models include 54 "moving with exterior packet" cases. This confirms the draft's caution that $J_N=J_I$ cannot be asserted unconditionally, which is exactly why §2 isolates the exception (3).

## 2. Citation audit

The closures cite only the following:

* L7b standing facts (§1 of the L7b draft): $a>1$ implies $C_C(T)=IW\le D$, $P'\le D$, $N/D\cong C_4$, and $W\le Z(N)$;
* L7b §§10c–10d and §14, with its review;
* the L8 transvection packet facts (accepted, from cosci / c5L8 / test2 §§2–3);
* the corrected descent rule: a common intrinsic $J\le D$ of equal order on all lines.

None of the following do-not-cite items is used: Lemma FF, CJ1, C8, H8.4, raw-square lift-independence, $C_P(M)=Z(M)$, or uniform transport across non-intrinsic flags. The draft also explicitly refuses to use its time-capped screens as proofs. **Citation audit passes.**

## 3. §§2–4: `aOne_alpha_eps1_elem` ($a=1$, $\alpha$, $\varepsilon\ne0$, $B$ and $C$ elementary)

I checked each step.

1. **Packet spaces.** $L_X(\chi)$ is a subspace because commutators are additive on the abelian normal $A$. $J_X$ is intrinsic: the CD member is unique ($B$ in $M$, $C$ in $N$ and the lines). $\dim L_I(\tau)=1$ because the sources are $U$, with kernel $R$ and image $\langle z\rangle$.
2. **$J_I\le J_M$.** Pull back along $M\to Q_0$ with $\chi'=\chi\circ\pi$. If $\chi$ and $\chi+\tau$ collapse to the same $\chi'$, this only enlarges $L_M(\chi')$, so the containment still holds. The draft's phrase "the same sources and targets work in $M$" glosses over this collapse, but it is harmless (minor presentational point).
3. **Equation (1), $J_{G_i}=J_I$.** In the moving case, sources differing by $R$ lie in $IW$. If $\chi(b_i)=1$, the only target is $z_i$. If $\chi(b_i)=0$, we get $L_I(\chi|_Q)$. All targets lie in $C\cap Z(G_i)\le\Omega_1=R$. Correct.
4. **Equation (2), $\Pi\le L_I(\varepsilon)$.** The map $v\mapsto[v,b_i]$ commutes with the $N$-action, so $[y_i,q]=\varepsilon(q)z_i$. Correct.
5. **Non-exceptional case.** An $I$-source cannot have a target in $W-R$, so $L_N=L_I$ and $J_N=J_I\le J_M$. Equality of orders under $f$ then gives one common intrinsic $J\ge\Pi\ne0$, and descent applies. Correct.
6. **Exception (3).** This forces $\chi=\varepsilon$ and a target $w'\in W-R$. Correct.
7. **§3, lifting obstruction.** $x$ commutes with an exterior $c$, $c^2=1$, $xc\in D$, and $f(xc)$ rises one height, which cannot continue past $s$. This yields $\varepsilon|_{K_*}\ne0$ and $\varphi^{j-1}q=\xi$. Correct. It uses $W\le Z(N)$ for "N fixes $w$", which is an L7b standing fact; the draft leaves this implicit (minor).
8. **(5).** Before stabilization, $[K_h:K_{h-1}]=2$, so $\varphi K_h=K_{h-1}$. The pullbacks stay in $I$, and reading forwards gives $f^k\Pi\le W\cap I=R$. Correct.
9. **(6).** $\varphi(Q)=Q_0$, so $\chi\circ\varphi\ne0$ for $\chi\notin\{0,\tau\}$. Correct.
10. **§4, $\eta$-argument.** Put $\eta=\varepsilon+\varepsilon\varphi^m$. Then $\eta$ vanishes on $L$ and not on $K_*$. Since $\Pi\le L_I(\eta)$, iterating forces $\eta\varphi^k\notin\{0,\tau\}$ for all $k$. This contradicts $\eta\varphi^s=0$. So the exception (3) is impossible, and the cell closes by item 5. **Correct.**

## 4. §6: `aLarge_n2_derived2` ($a\ge4$, $n=2$, $Q$ Klein, $I$ elementary, $[I:U]=2$, $|S'|=2$)

1. **Case split.** The cases are (α) $X\not\le Y$; (β) $X\le Y$ with $Y$ odd; (γ) $\tilde Y=CD$. These are exhaustive.
2. **(β) reduces to (γ).** $F=C_C(\tilde Y)\le C_C(T)=IW\le D$ by the $a>1$ standing fact. Also $\Phi(\tilde Y)\le F$, so $\tilde Y$ has no odd elements, i.e. $\tilde Y=CD$. Correct.
3. **(γ) gives a contradiction.**
   * $d\in\tilde Y$ gives $d^2,[C_0,d]\in IW$.
   * Since $S$ is nonabelian, some $[y,d]\in wI$, so $W\le IM'$.
   * Hence $M/IM'$ is elementary, $\Phi(M)\le IM'$, and $\Phi(N)\le FN'\le D$ (using $P'\le D$).
   * This contradicts $N/D\cong C_4$. Correct.
4. **(α), setup.** $F\cap I=R$, $|F:R|=4$, $F=W\langle t^2\rangle$ and $F\cap C_0=W$. The image of $D_C(g)$ lies in $\langle wI\rangle$, so $V_M=\Pi$ and $V_N=f(\Pi)\le R$. $D_B(d)$ kills $T/I$ by the strict bound. Correct.
5. **(α), odd elements.** $t$ and $td$ both act nontrivially on $X$, since otherwise $S$ would be abelian. Hence $[I,t]=[I,td]=V_N$ (of order 4) and $[I,Q]=V_N\ni p$. Equation (9) together with the fixed hyperplane $X\cap Y$ lets $C$ be replaced by $C_0$. Correct.
6. **(α), $p\notin\Pi$ is impossible.** $[B,M]\le F_*$, $F_*\cap I=U$ and $[F_*,C_0]=f^{-1}(V_N)=\Pi$. This contradicts $p\in P(x_b,C_0/I)$. Correct.
7. **(α), $p\in\Pi$.**
   * Choose $b$ with $z_b=p$.
   * $C_G(C/V)$ is normal and contains $N'$ and the $[n,b]$. So on that line $[C,G_i']=V_N$.
   * The order is constant across lines, so the line rule gives $V_N$ on every line.
   * Then $\Pi\le V_N$, so $V_M=V_N=\Pi$ is a common intrinsic $J\le D$, and descent applies. **Correct.**

## 5. Non-claimed sections

§§5, 5a, 5b and 7a–7f are labelled as partial reductions and estimates. The draft explicitly says (end of §8) that they "do not identify all flag subgroups intrinsically, so they are not a uniform closure". I accept none of them as closures, and the draft claims none. The three open cells are recorded exactly as the draft states them.

## 6. Minor issues (non-blocking)

* §2: the collapse $\chi,\chi+\tau\mapsto\chi'$ should be stated explicitly in "$J_I\le J_M$".
* §3: cite $W\le Z(N)$ (L7b §1) for "N fixes $w$".
* §8: the screens should say that `L9RankDrop` in `_shift.g` is not time-capped and takes about 7 minutes. It also helps to note that the time-capped counts in `_half.g`, `_family.g` and `_shift.g` differ between runs.

## 7. Recommendation

Mark `aOne_alpha_eps1_elem` and `aLarge_n2_derived2` as closed sub-branches. Keep `leaf_O4_strictEven_partialOne` open, with the residual cells `aOne_alpha_eps0_elem`, `aLarge_nMore_tight` and `aLarge_nMore_slack`. Do not remove the skeleton `sorry`.
