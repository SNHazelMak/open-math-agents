# L9 adversarial review — `leaf_O2_b_draft.md`

**Verdict: major. No whole leaf or named L7 residual cell closes.** The square-chain obstruction is valid after a local correction. It is conditional on a start, and in some of the listed cases such a start is impossible from the definitions alone. The start-existence lemma is out of range in alternative 3. The descent and square-membership claims in §5 do not follow. Retain the four residual cells of `CASETREE.md` line 554, including alternative 1 at $k=1$.

## Mechanical screen

* Reran `leaf_O2_b_check.g` unchanged with GAP 4.16.1. Result: `identity tests 212512 case2 markings 400 failures 0`. GAP warned about globals in the lambdas, but completed. These test F2 at orders 32 and 64 and F1 at order 32, not ST, the contact hypotheses, or §5.
* Independent GAP check: in every nonabelian SmallGroup of order 16 or 32, for each involution $s$ with $[s,G]$ central of order two, each maximal subgroup $X$ missing $s$, and each $v\in G$, exactly one $d$ of $v,vs$ lies in $X$ and $d^2v^{-2}\in[s,G]$. **23,488 tests, zero failures.** Here $X$ models the index-two adjustment inside the even subgroup, not inside all of $N$.
* Independent binary check for $2\le l\le n\le6$: take $f$ to shift the first $l$ coordinates down and fix the rest. Enumerate all complements to $L_{k-1}$ as graphs into $L_{k-1}$ for $1\le k\le l$. All **3,757** have exactly one nonzero vector in $L_k$, odd when $k=l$. For each of the 15 pairs $(n,l)$, at $k=l+1$ the stable summand complements $L_l$, is entirely even, and $L_k\setminus L_{k-1}$ is empty. These are tests of the linear implication, not witness claims.
* Independent GAP control for §5: let $f_i$ be `Pcgs(SmallGroup(128,997))`. Use $M=\langle f_1,f_2,f_4,f_5,f_6\rangle$, $N=\langle f_1,f_3f_4,f_5,f_6,f_7\rangle$ and send the displayed generators of $M$ respectively to $f_3f_4,f_1f_5f_6,f_6,f_7,f_5$. GAP verified bijectivity, the two required quotients and $MN=P$. For $v=f_1\in D$, $v^2=f_5$ generates a normal subgroup $J_0\le D$ of order two, but $\alpha(v^2)=f_7\notin D$. Even a one-step guarantee need not iterate: in $P\times M$ use $M\times M,N\times M$ and $(a,b)\mapsto(\alpha(b),a)$. Then $J_0\times1$ stays in the intersection for one step but not two. These are controls against the bare membership inference, **not** counterexamples with the full O2 hypotheses or the specific flag subgroup.

## Sources and §1

The target is `Skeleton.lean:4802`, branch $(2,1)$ with $H_P\not\le N$ and $H_PM\ne P$, not the order-8192 class called O2 in `aletheia/CONTEXT.md`. I checked the context's exclusions: no refuted round-12/13 step, raw-square lift independence, FF, or other prohibited result is needed. The 8192 bound is recorded as conditional on earlier rounds; it does no work here.

* F1 is `CONTEXT.md` Lemma A and Case 2: in $N/D=C_4$, the even subgroup is $(N\cap K)/D$, of order two. F2 holds: $1=[s^2,v]=[s,v]^s[s,v]=[s,v]^2$ under the stated commutation hypothesis.
* F3 uses the **reviewed local** L7 §§1–2 hypotheses, not a standalone theorem of `CONTEXT.md`. Identify $N/F=P/H$ via $vF\mapsto vH$. Then $f(L_{i+1})=L_i\cap Q_0$ and $|\ker f|=2$ give the quoted filtration. The $V_i$ are descending by their recursion.
* F4 needs **$J\ne1$**. With that repair this is the direct induced-isomorphism argument of round 2 Lemma 10 / `CASETREE.md` F13: $\alpha$ preserves $J$, and the three overgroup isomorphisms must preserve it as well. Normality in $P$ alone does not ensure the latter.

## §§2–4: what the square chain proves

**SQ and SQ_k.** Line 52's $N\subseteq D\cup t^2D$ is false: the right side is $N\cap K$. Instead use the inductive hypothesis $v_i^2\in D$ to put $v_i$ in that subgroup. Now $s$ interchanges its two $D$-cosets. For $i<l$, the adjusted $d_i$ has $d_i^2\in v_i^2\langle\sigma\rangle$ and $f(\alpha(d_i)F)=v_iF$, so the next height increases by one. Height $l$ forces oddness, contradicting the square condition. This proves SQ. For SQ_k take $1\le k\le l$; the stronger, more useful invariant is

$$
v_i^2\in\alpha^{i-k}(Z)\langle\alpha(\sigma),\ldots,\alpha^{i-k}(\sigma)\rangle
\quad (k\le i\le l),
$$

with empty second factor at $i=k$. This follows by multiplying on the right before applying $\alpha$. Only $l-k$ forward steps in $D$ are needed for **both** $Z$ and $\sigma$.

**Earlier applications.** L7 §2 uses $V_{j-1}$, a scalar $\sigma$ possibly equal to $c$, and the separately constructed involution $\alpha(d_0)$. On the smaller $V_j$ the actor already centralizes everything. L7 §7.2 at $k=1$ uses a whole-plane maximum and $b=\alpha(c)$ with $c\in E$. L6 §8 uses $V=N$, $s=h=\alpha(w)$, scalar $p$, and a hypothetical involution in $xA$; its image is **not** in $V_1=\alpha(D)$ since $x\notin D$ on the line. It excludes that lift, not the whole §8 case without the remaining argument. Line 67's reference is wrong: see L7 §2 and §§6.1, 7, not (9), and start the commutator-image inclusion at $i=1$, not $0$. The table does not recover all earlier closures.

**ST.** Use the line convention $j=0$ of L7 §7.1. In the range $2\le k\le l$ put $B=V_{j+k-1}F/F$. The pre-contact calculation of L7 §7.1 gives $B\cap L_{k-1}=0$ and $\dim B\ge n-k+1$. Consequently $\dim(B\cap L_k)\ge1$, proving both assertions; the persistence of $hA$ is needed only up to this contact. For alternative 3 there is **no established $k\le l$** (L7 §8). If $k>l$, ST(2) asks for a member of the empty set, and §7.1's odd-element argument is unavailable. If $k=l$, every start at that height is already odd, so $v_k^2\notin D$ before invoking SQ_k.

**Proposition 4.1.** For R1.3 and plane alternatives 1 and 2 with $2\le k\le l$, L7 §7.1 supplies $s\in W_{j+k}\le F_{j+k-1}$ on the exterior $h$ line, scalar $b\in R$ on $V_{j+k-1}$, and $b\in E$. The recursion gives the required invariance of $V$. Thus the conditional exclusion of a start satisfying §3 is valid. No such start is produced. To avoid changing the definition in line 94, set $D_0=D$, $D_{r+1}=D\cap\alpha^{-1}(D_r)$. The precise square test is $v_k^2\in D_{l-k}$, taking $Z=\langle v_k^2\rangle$; containment in a smaller proposed source is only sufficient.

For **alternative 3**, line 106 assumes the negation of the case. The tight-line scalar is $b\notin E$. L7 (17) at $l=k=2$ says $c\in\alpha(E)$ and $E=\langle c,\alpha^{-1}(c)\rangle$, not $b\in E$; a shift $e_0\mapsto e_1\mapsto e_2\mapsto e_3$ with $c=e_1,b=e_3,E=\langle e_0,e_1\rangle$ illustrates the distinction. The $k>2$ disjunction does not imply it either. A **restricted repair** for $k\le l$ is possible: the pre-contact ranks and odd lift of §7.1 use the distance bound, not $b\in E$ once that bound is imposed. Since $b=\alpha^k(c)$ and $c\in E$, one has $\alpha^i(b)\in D$ for $0\le i\le l-k$ by L7 §2 transport. Use the shortened invariant above. This does not prove the missing bound, ST or a useful start for $k>l$.

**Remark 4.3.** Even squares lie in $F\cap D$ by elementary $Q$, hence in $A$ on the line and in $A$ on the plane using the scalar $y_0$ detecting $xA$ (L7 §7). This is not the forward-iterate test. The cited cut 4 is in `cosci/c5L8/test1/report.md`, not test2 (which treats rank $(1,1)$); `test1/referee.md` §2.5 requires a CD justification for the O2 step. Even granting the inclusions, the centre $U$ there is not the indexed $U_i$ here. With L7's notation $U_i\le A\le F$ and $b\in F$, so $U_i\langle b\rangle$ cannot even project to a nonzero height. The final caveat correctly withdraws table line 143's $k=1$ closure in alternative 1.

## §5: the proposed necessary conditions

1. L7 §7 uses $S_*=S_A\langle z,b\rangle$, **not** $S_A\langle c,b\rangle$ on the plane: $c$ is old and $z\notin S_F$. Also $\alpha^{-1}(\mathcal P)$ contains $E$; in alternative 3 one cannot insert $E=\langle c,b\rangle$.
2. The intrinsic record is $\mathcal P+Y_{\rm flag}$ with the **particular** stable summand from L7 §§6.1, 7. The largest normal $\alpha$-stable subgroup of $D$ need not have been identified by any common intrinsic rule on the $G_v$. Enlarging the record by it does not justify F4. On the line one can recover NS-1 **with $Y_{\rm flag}$ instead**: if $z_{k+l+1}$ were in the corrected record times $S_*$, the whole product would map into itself by $\alpha(S_*)=S_F\langle b_1\rangle$, shift of the planes and stability of $Y_{\rm flag}$. Finiteness would give equality and descent. This does not establish the asserted exclusion for the larger $Y$.
3. Even granting intrinsicity, $v^2\in J$ does not imply $v^2\in J\cap D_{l-k}$. Intersecting with an unspecified inverse-image closure can discard the element one needs. No proof bounds all these iterates; in particular tracking the last colour of the flag through one more step does not track it through $l-k$ steps. NS-2 as a general conclusion is unsupported.

**Accounting.** Retain only the conditional square obstruction with its range and repairs. R1.3 ($k=l$ or $2\le k<l/2$), plane 1 ($1\le k\le l$), plane 2 ($2\le k\le l$), and plane 3 ($k\ge2$, including $k>l$, with (17) when $l=2$) all remain open. The claim that a single uniform start-existence problem replaces the leaf is not justified. No Lean change is warranted.
