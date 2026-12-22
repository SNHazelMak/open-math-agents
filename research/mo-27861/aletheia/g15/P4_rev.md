# P4 (revised) — Order 512 at the minimum of a periodic 2-group Aut-orbit: reduction to a finite list (partial)

Revision of `P4_gen.md`, responding to `P4_ver1.md` (verdict *fixable*).

* **Step 1 repaired.** The identity $|T|=|\operatorname{Hom}(U,Z)|$ needs the absence of a nontrivial abelian direct factor (O2 §2). That hypothesis is proved below for the chosen $P$ (Step 1a), using the order-256 census re-checked in this revision. An independent, census-free argument (Step 1b) gives the inequality the search actually uses, $|T|\ge 2^{t_0}$, without the identity. Either one closes the gap; the lists depend only on $v+t_0\le 9$.
* **Scope corrected.** The enumeration is all ids for $3\le m\le 6$, and ids $1,\ldots,1090$ for $m=7$. It is not "all ids" for $m=7$.
* **P2 (A1) applied.** The strict inequality eliminates 4 of the 14 order-64 pairs and 17 of the 20 order-128 pairs that survived F1/F2, and it eliminates the unrecomputed pair at id 1090. The lists below are the reduced ones (21 pairs, not 42).
* **Boundary of the order-256 run.** No survivor for ids $1,\ldots,332$. The log has a completed `maps` line for one centre of id 333, which fails (3), but the run then stopped inside a coset enumeration without naming the id, so id 333 is not claimed fully excluded. Ids $28047,\ldots,56092$ have no survivor.
* **Next step corrected.** Surviving data include sources of order $1024$ (and every $m=8$ source has order at least $1024$). A good restriction to the multiplier does not by itself specify an extension.

## Claim

Let $G_{i+1}\cong\operatorname{Aut}G_i$ be a nonconstant periodic orbit of finite $2$-groups whose minimum order is $2^9$. Let $P$ be the member chosen as in P3 §1 (the source of an edge entering the minimum from above if orders vary; a member of maximum centre order if orders are constant), $A=\operatorname{Aut}P$, $|A|=2^9$, $Z=Z(P)$, $I=P/Z$, $m=\log_2|I|$, $n=\log_2|Z|$, $W=I^{ab}$. Then $\exp Z\ge 4$, $4\le m\le 8$ (so $|P:Z(P)|\ge 16$), $P$ has no nontrivial abelian direct factor, and:

1. If $m\le 6$, the pair $(I,Z)$ is one of the following **18** pairs (SmallGroup ids of $I$; abelian invariants of $Z$). In all of them $m+n=9$, so $|P|=|A|=512$ and the orbit has constant order $512$:
   * $m=4$: $(16,3)$ with $Z\in\{C_8{\times}C_4,\ C_{16}{\times}C_2,\ C_{32}\}$;
   * $m=5$: $(32,2),C_8{\times}C_2$; $(32,6),C_{16}$; $(32,9),C_8{\times}C_2$; $(32,9),C_{16}$; $(32,24),C_{16}$;
   * $m=6$: $(64,8),C_8$; $(64,18),C_8$; $(64,32),C_8$; $(64,34),C_8$; $(64,35),C_8$; $(64,67),C_8$; $(64,90),C_8$; $(64,91),C_8$; $(64,99),C_8$; $(64,123),C_8$.
2. If $m=7$ and $I=\mathrm{SmallGroup}(128,i)$ with $i\le 1090$, then $(i,Z)$ is one of $(2,C_4{\times}C_2)$, $(65,C_4)$, $(75,C_4)$. The first has $|P|=1024$; the other two have $|P|=512$.
3. If $m=8$ then $I=\mathrm{SmallGroup}(256,i)$ with $i\le 28046$. The range $28047\le i\le 56092$ is excluded, and ids $1,\ldots,332$ contribute no survivor. (Id $333$ is not claimed excluded.)

The remaining open parts of the order-512 minimum are therefore: these 21 pairs, $m=7$ with $i>1090$, and $m=8$ with $333\le i\le 28046$.

**Status: partial.** The full bound $|G|\ge 2^{10}$ is *not* proved.

## Proof

Notation as in `P4_gen.md`: $v=\log|I:Z(I)|$, $u=\log|Z(I)|$, $U=P/P'$, $t=\log|T|$ where $T$ is the group of automorphisms trivial on $I$, $o=\log|A:I|=9-m$, $e=\log\exp Z$. Facts cited from P2, P3 and O2 are used as verified there.

**Step 0.** By P3 every member has order $\ge 2^9$, and an elementary-abelian centre anywhere forces every member to have order $\ge 2^{11}$, so $e\ge 2$. The chosen $P$ satisfies the local extremal conditions of P2 (C), hence has class $\ge 3$, $I$ nonabelian, $n\ge 2$, $v\ge 2$ and H2. Class $\ge 3$ also forces $Z(I)\ne 1$ and, since $P/Z_2$ is noncyclic, $v\ge 2$ is the same statement as $|P:Z_2|\ge 4$. Webb's centre-fixing form of Gaschütz gives $o\ge 1$, so $m\le 8$. The minimum order gives $m+n\ge 9$, and H2 gives $o\le n$. If orders vary, the chosen edge enters the minimum from above, so $o<n$. If $m+n=9$, then $o=n$, so the edge cannot enter from above and the whole orbit has constant order $512$.

**Step 1a (no abelian direct factor; restores Adney–Yen).** Suppose $P=H\times C_{2^a}$ with $a\ge 1$ and $H$ nonabelian. (If an abelian direct factor is noncyclic, split off one cyclic factor and absorb the rest into $H$; the complement stays nonabelian because $P$ is nonabelian.) O2 §2 (1) gives
$$
|A|\ \ge\ |\operatorname{Aut}H|\cdot\varphi(2^a)\cdot|\operatorname{Hom}(H,C_{2^a})|\cdot|\operatorname{Hom}(C_{2^a},Z(H))|.
$$
Here $\varphi(2^a)=2^{a-1}$ and $|\operatorname{Hom}(C_{2^a},Z(H))|=|\Omega_a Z(H)|\ge 2$. Since $H$ is nonabelian, $d(H)\ge 2$, so $|\operatorname{Hom}(H,C_2)|=|H:\Phi(H)|\ge 4$, and this injects into $|\operatorname{Hom}(H,C_{2^a})|$. Thus
$$
512\ \ge\ |\operatorname{Aut}H|\cdot 2^{a+2}.
$$
Webb gives $|\operatorname{Aut}H|\ge 2^{m+1}$, so $m\le 6-a$.

If $m\le 4$, Davitt applies to $H$: it is a noncyclic $2$-group with $|H:Z(H)|=2^m\le 2^4$. The order hypothesis holds, because $|\operatorname{Aut}H|\ge 2^m\ge 8$ and the shear bound give $512\ge 2^{a+5}$, so $a\le 4$ and $|H|=|P|/2^a\ge 32$. Hence $|H|$ divides $|\operatorname{Aut}H|$, and
$$
512\ \ge\ |H|\cdot 2^{a+2}\ =\ 4|P|\ \ge\ 2048,
$$
a contradiction. Thus $m\ge 5$. Combined with $m\le 6-a$ and $a\ge 1$ this forces $a=1$, $m=5$, and equality in every estimate used above: $|\operatorname{Aut}H|=2^{6}=64$, $|\operatorname{Hom}(H,C_2)|=4$ and $|\Omega_1 Z(H)|=2$. In particular $Z(H)$ is cyclic. A nontrivial abelian direct factor of $H$ would make $Z(H)$ noncyclic (both that factor and the centre of its nonabelian complement are nontrivial), so $H$ is purely nonabelian.

Now $|P|=2|H|\ge 512$, so $|H|\ge 256$ and $|Z(H)|=|H|/32\ge 8$. By P3 (1), applied to this $P$, the constant centre exponent satisfies $\exp Z(P)\le\exp U$. Here $U=H^{ab}\times C_2$ and $Z(P)=Z(H)\times C_2$ with $\exp Z(H)\ge 8>2$, so $\exp H^{ab}\ge |Z(H)|$. Adney–Yen on the purely nonabelian group $H$ (O2 §2) gives $|T_H|=|\operatorname{Hom}(H^{ab},Z(H))|$ and
$$
|\operatorname{Aut}H|\ \ge\ 2^{v}|T_H|,
$$
because $T_H\cap\operatorname{Inn}H\cong Z(I)$ and $v(H)=v(P)\ge 2$. The largest cyclic factor of $H^{ab}$ has order at least $|Z(H)|$, so it contributes $|Z(H)|$ to the Hom count, and each of the other $d(H)-1\ge 1$ factors contributes at least $|\Omega_1 Z(H)|=2$. Thus $|T_H|\ge 2|Z(H)|$ and
$$
64\ \ge\ 2^v|T_H|\ \ge\ 8|Z(H)|,
$$
so $|Z(H)|\le 8$. Therefore $|Z(H)|=8$, $|H|=256$ and $|\operatorname{Aut}H|=64$.

This is impossible: the census files `search/out/ag_256_*.txt` contain each of the $56092$ groups of order $256$ exactly once, and every noncyclic group has $|\operatorname{Aut}|\ge 256$ (re-scanned in this revision; the same fact is recorded for all noncyclic $2$-groups through order $256$ in P3 §5). Contradiction.

Hence $P$ has no nontrivial abelian direct factor. O2 §2 then gives $|T|=|\operatorname{Hom}(U,Z)|$.

**Step 1 (counting).** Since $T\cap I=Z(I)$, $|IT|=2^v|T|\le 2^9$. P3 (1) gives $\exp U\ge\exp Z$, and $U\twoheadrightarrow W$ with invariant factors of $U$ dominating those of $W$. Let $U'$ be $W$ with its largest cyclic factor raised to $\exp Z$, and set $t_0=\log|\operatorname{Hom}(U',Z)|$. The factors of $U$ dominate those of $U'$, so $t=\log|\operatorname{Hom}(U,Z)|\ge t_0$ and $v+t_0\le 9$. In particular $d(W)\ge 2$ (P2 (C2)) gives $t_0\ge n+1$, hence $n\le 6$. So $Z$ ranges over abelian $2$-groups of order $4,\ldots,64$ with exponent at least $4$.

**Step 1b (census-free alternative for the same filter).** This is not required after Step 1a; it shows that the search inequality does not depend on the census. Write $P=H\times B$ with $H$ purely nonabelian and $B$ abelian. Then $H\ne 1$, $Z=Z(H)\times B$ and $S=H^{ab}$. For $f\in\operatorname{Hom}(H,Z)$ write $f(h)=f_Z(h)f_B(h)$. The shift $\tau_f(hb)=hf(h)b$ is a homomorphism. The map $\psi(h)=hf_Z(h)$ is a central endomorphism of $H$, hence an automorphism by Adney–Yen, so $\tau_f$ is injective and lies in $T$. Distinct $f$ give distinct shifts, and $|T|\ge|\operatorname{Hom}(S,Z)|$.

For $v\in\operatorname{Hom}(B,Z(H))$ and $\beta\in\operatorname{Aut}B$, the shear $\sigma_v(hb)=hv(b)b$ and the extension $\varepsilon_\beta(hb)=h\beta(b)$ also lie in $T$. The composites $\tau_f\circ\sigma_v\circ\varepsilon_\beta$ are distinct: restriction to $H$ recovers $f$, the $B$-component of the image of $B$ recovers $\beta$, and the $Z(H)$-component then recovers $v$. Hence
$$
|T|\ \ge\ |\operatorname{Hom}(S,Z)|\cdot|\operatorname{Hom}(B,Z(H))|\cdot|\operatorname{Aut}B|.
$$

If $\exp S\ge\exp Z$, then $S\twoheadrightarrow W$ and the largest factor of $S$ has order at least $\exp Z$, so the factors of $S$ dominate those of $U'$ and $|T|\ge|\operatorname{Hom}(S,Z)|\ge 2^{t_0}$.

If $\exp S<\exp Z$, then P3 (1) forces $\exp B=\exp Z$ (since $U=S\times B$), so $B\ne 1$. Write $B=\langle x\rangle\times C$ with $|x|=\exp B=2^e$, $e\ge 2$. Then $|\operatorname{Hom}(B,Z(H))|\ge|\operatorname{Hom}(C_{2^e},Z(H))|=|Z(H)|$, because $e\ge\log\exp Z(H)$. The maps $x\mapsto x^sc$ for $s$ odd and $c\in C$, extended by the identity on $C$, are automorphisms: $(x^sc)^{2^{e-1}}=x^{2^{e-1}}c^{2^{e-1}}\ne 1$ since the two factors meet trivially. There are $\varphi(2^e)|C|=|B|/2$ of them, so $|\operatorname{Aut}B|\ge|B|/2$ and the last two factors contribute at least $|Z|/2$. Also $S\twoheadrightarrow W$, so $|\operatorname{Hom}(S,Z)|\ge|\operatorname{Hom}(W,Z)|$. Here $\exp W\le\exp S<\exp Z$, so the largest factor $2^{w_1}$ of $W$ satisfies $w_1<e$, and $w_1\ge 1$ because $W$ is a nontrivial $2$-group abelianization. Thus $|\Omega_{w_1}Z|\ge 2$ and, writing $\mathrm{tail}$ for the Hom contribution of the remaining factors of $W$,
$$
|T|\ \ge\ |\operatorname{Hom}(W,Z)|\cdot|Z|/2\ \ge\ 2\cdot\mathrm{tail}\cdot|Z|/2\ =\ |\operatorname{Hom}(U',Z)|.
$$
In both cases $|T|\ge 2^{t_0}$. With $|IT|=2^v|T|$ this is again $v+t_0\le 9$. No search change follows from using Step 1b instead of Step 1a.

**Step 2 (embedding, P2 (A)).** $Z_2(P)/Z\cong Z(I)$ embeds in $\operatorname{Hom}(W,Z)$. The search tests the termwise embedding of invariant lists.

**Step 2b (P2 (A1)).** H2 and $Z(I)\ne 1$ give $|\operatorname{Hom}(W,Z)|<|Z|\cdot|Z(I)|$. Pairs violating this strict inequality are discarded before any cover is built. This is a necessary condition, not an extra hypothesis.

**Step 3 (Schur cover, P3 §5).** With $C\to I$ a Schur cover of kernel $K\cong M(I)$: $\exp K\ge\exp Z(I)$, and
$$
|\operatorname{Aut}I|\,|\operatorname{Aut}Z|\ \le\ |A|\,R\ =\ 2^9 R,
$$
where $R$ is the number of good $\chi\in\operatorname{Hom}(K,Z)$. The proof of (3) in P3 §5 counts marked central extensions and does not use $|A|\le 2^8$. The Möbius formula for $R$ is as in `P4_gen.md`: on $\Omega_1 Z(I)$ the commutators with lifts are bilinear and of exponent $2$, the subspaces $E_\chi$ are as described, and
$$
R=\sum_{E\le V}(-1)^{\dim E}2^{\binom{\dim E}{2}}|\operatorname{Hom}(K/K_E,Z)|,
$$
with $\mu(0,E)=(-1)^j 2^{\binom{j}{2}}$. The zero map is never good, because $Z(I)$ contains an involution, so the strict raw cutoff $|\operatorname{Aut}I|\,|\operatorname{Aut}Z|\ge 2^9|\operatorname{Hom}(K,Z)|$ is valid.

**Step 4.** (F1) Cyclic $Z$ and $e\ge 2$ force $\exp W\ge 4$ (P3 §1). (F2) If $m\le 4$, Davitt gives that $|P|$ divides $|A|$, hence $m+n=9$.

**Step 5 (enumeration).** For each nonabelian $I$ of order $2^m$, all ids for $3\le m\le 6$ and ids $1,\ldots,1090$ for $m=7$, and for $m=8$ the ids $28047,\ldots,56092$ together with $1,\ldots,332$, and each admissible $Z$, apply Steps 1–4. Every elimination is by one of those necessary conditions, so any pair arising from a genuine $P$ in the covered range is in the list.

The $m=7$ range is closed at the last id. For $I=\mathrm{SmallGroup}(128,1090)$ the logged invariants are $v=4$ and $W$ of type $(2,1,1,1)$. Then $d(W)=4$ gives $t_0\ge n+3$, so $v+t_0\le 9$ forces $n\le 2$. The only admissible centre is $C_4$. For that centre both sides of (A1) equal $32$, so (A1) eliminates it (the log also has $R=0$). There is no unreported centre at id $1090$.

Applying F1 and F2 to the logged survivors of (3) produces $0,3,5,14,20$ pairs for $m=3,\ldots,7$ in the covered ranges. P2 (A1) then removes the four $m=6$ pairs with $Z=C_4\times C_2$ (ids $8,12,21,38$) and every listed $m=7$ pair with $Z=C_4$ except ids $65$ and $75$, and it keeps $(128,2)$ with $Z=C_4\times C_2$. The surviving lists are exactly those in the claim: $18$ pairs for $m\le 6$ and $3$ pairs for $m=7$, $i\le 1090$. $\square$

## Computational checks (GAP 4.16.1)

The searches `P4_core.g`, `P4_check_ctl.g`, `P4_check_small.g`, `P4_check_256_1.g` and `P4_check_256_2.g` are unchanged from the generator and are used only as logs. New or re-run checks:

* Census re-scan of all $141$ files `search/out/ag_256_*.txt`: $56092$ rows, ids $1$ through $56092$ once each. Minimum $|\operatorname{Aut}|$ among noncyclic groups is $256$; there is no shrink. This is the numerical step in Step 1a.
* `P4_screen.g` (revised) recomputes: D8 control; six P3 good-map values; $260$ Möbius-versus-brute checks for $m=3..5$; inequality (3) with $R\ge 1$ on all $53$ nonabelian groups of order $16$ and $32$; the full search for $m=3..6$ with F1, F2 and (A1), matching the $18$ pairs of the claim; the P3 control at bound $2^8$, $m=5$ (no cyclic-$Z$ survivor); (A1) on all $42$ pre-(A1) pairs, matching the $21$ pairs of the claim; $|T|\ge|\operatorname{Hom}(U',Z)|$ on the $51$ nonabelian groups of order $8,16,32$ with $\exp U\ge\exp Z$; and the direct product $D_{16}\times C_4$, with $|\operatorname{Aut}|=512$, $|T|=64$, $|\operatorname{Hom}(U,Z)|=128$ and raised lower bound $32$. Output ends `SCREEN PASS` (see `P4_screen.out`).
* The order-$64$ and order-$128$ survivor lines used for the (A1) reduction are the `SURVIVOR` records in `P4_check_small.out`. The verifier's `P4_ver1_strict.out` already recorded the same $18+3$ pairs and, on ids $1057..1090$, no survivor of (A1). The maps line
  `maps [ 7, 1090, [ 4 ], [ 4, 2, 2, 2 ], [ 2, 2, 2 ], 4, 5, 8192, [ 2, 2, 2, 2, 2, 2 ], 0 ]`
  is the id-$1090$ record used above.
* `P4_check_256_2.out`: $m=8$, ids $28047..56092$, stats `[28040,35,10,0,0]`, no survivor.
* `P4_check_256_1.out`: no survivor through id $332$; a completed maps line for id $333$, $Z=C_4$, with $R=2$, after which a coset enumeration stops the run. The failing id is not identified. Prefix retained through $332$ only.

## Relevance

The order-$512$ minimum is reduced to explicit central-quotient data: $|P:Z(P)|\ge 16$, $\exp Z(P)\ge 4$, no abelian direct factor, and for $|P:Z(P)|\le 64$ only $18$ pairs $(I,Z)$, all with $|P|=512$. For $|P:Z(P)|=128$ and SmallGroup index at most $1090$, only three pairs remain, one of them a drop from order $1024$. The upper half of the groups of order $256$, and the first $332$ ids, contribute nothing.

What does **not** finish the case: constructing only groups of order $512$. The pair $(128,2)$ with $Z=C_4\times C_2$ has source order $1024$, every $m=8$ source has order at least $1024$, and $m=7$ with $i>1090$ is open. A good map on the multiplier is only the restriction of a relation map. As in P3 §5, the extension data are the relation maps on the free-abelian quotient of $N/[L,N]$, modulo the $\operatorname{Hom}(L,Z)$ action of changing lifts. Those extensions, including the dropping sources, are the remaining computation.
