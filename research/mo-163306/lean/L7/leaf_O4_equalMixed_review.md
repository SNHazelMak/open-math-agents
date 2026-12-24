# Review: `L7/leaf_O4_equalMixed_draft.md` (leaf_O4_equalMixed)

**Verdict: minor.** The draft says it is a partial proof: "No open Lean leaf is claimed closed". This review confirms that. The leaf **stays open**: six rows remain, C/M × line/plane/double, inside EM-ker-conf/EM-ker-mov. Every sub-branch closure the draft does claim checks out, apart from wording and gloss issues listed under "Minor issues". Those sub-branches can be recorded as closed.

## 1. Mechanical screen

The reviewer re-ran both GAP 4.16.1 scripts. Both exited with code 0 and no `Assert` failures. All counters match the numbers in §9 of the draft.

- `leaf_O4_equalMixed_check.g` (output in `_results/rev_equalMixed_check.out`):
  - graph counters `[0,171,202,0,7,64,23,193]`
  - square/overlap counters `[12256,694,3384,3812,218,128]`
  - sharp controls M64 plane-only and N512 equal-detached, trace 16
  - `[384,384,384]`
  - `[39,35]`
  - `[346,13835,1935,1308,1464]`
- `leaf_O4_equalMixed_boundary.g` (output in `_results/rev_equalMixed_boundary.out`):
  - `[1196,93600]`
  - `[32,31,16]`
  - `[1664,640,30,3,832]`

These runs are local sanity controls of single lemmas: norm identities, the weight bound, line profiles and the transposition. They are not a search for witnesses. No counterexample to any lemma appeared.

## 2. Citation audit

The draft cites only the following:

- the CONTEXT.md proved facts: the CD/centralizer setup, FULL/PARTIAL, F13-style descent of subgroups preserved by all allowed maps, and the fixed-index rule;
- Lemma X (`L6/xcut`, accepted);
- the L5 §3 boundary calculation, giving $J_2/X\simeq C_2^3$ at $a=4$ (accepted);
- the L6(b) closures: EM-ext-res, the miss rows, $K_0=UW$ (accepted), and L6(b) §4 constraint (1).

No do-not-cite item is used. In particular the draft does not use the raw squares $b_v$, H8.4, C8, CJ1, the r12 steps, $C_P(M)=Z(M)$ or $Z(P)\le D$.

The draft treats $V_N=UW$ as a **constraint**, which is correct and agrees with the L6(b) review. The L7_b review listed it as closed, and that was wrong. Here only the narrower intersection in §8.5 is closed.

## 3. Step check of the claimed closures

1. **§5, μ=1.** Lemma (4) says that $A_0E$ dominates. Maximal admissible orders therefore agree across $X,D,M,N$, and the maximizers are optimal.
   - Lines have no exterior maximizers.
   - $B^2=C^2=I^2$ descends, so $E$ is elementary.
   - This kills Equal-line and Double, and Equal-plane then forces $T(L)\not\le X$.
   - **Correct.** It closes μ=1 Equal-line and Double, and all of μ=1 with $T(L)\le X$, in both kernel cells.
2. **§7, FULL a=4 ⇒ $H/X$ elementary.**
   - $H/X$ splits over $F/X$ as a plane acting on a plane.
   - A nontrivial action gives non-isomorphic line preimages $G_v/J$, which contradicts the line isomorphisms.
   - **Correct.**
3. **§7, one-step exit in the confined alternative $T(X)\le E$.**
   - $Q$ must be moved by some map, otherwise $Q$ descends.
   - $\phi^{-1}(Q)\le T(H)\le F$, and $Y_M$ projects onto $V$. Hence $p\ge 4d\ge 8$.
   - **Correct.**
4. **§8, $a=e=4$ with $X$ abelian.**
   - §8.1: with $p=8$, the plane transported from $C/W$ gives a $J_2$-orbit of length two on $B$, which contradicts §2. **Correct.**
   - §8.2: the operator algebra, $2B\le U$, $TG=GT$ through the rank of $K'i$ versus $Si=z$, and (10), $[C,H]\le I$. **Correct.**
   - §8.3–8.4: (11)–(12) with $P_0=Z$, then the count of rank-one columns per line and their output lines. Two or three columns occur, and the exceptional line has a single output line. This contradicts the line isomorphisms. **Correct.**
   - **The whole boundary is closed.**
5. **§8.5.**
   - (14) holds: $C_J(K)=E\phi(E)$, $|E\cap K|=|\phi(E)\cap K|=|E|/p$, and their product is $Z(K)$.
   - At $[X:E]=4$, $|X'|=2$ and $d\in I$. Gaps have $\rho=2p$. $p=1$ is excluded by projection onto $V$, and $p=2$ by §2.
   - Odd gap: $[u,t]=z\in\phi(X')$. **Correct.**
   - Even gap: $\rho\le8$ forces $(4,8)$. $E\cap\phi(X)=CB_0$, and $[B_0,J_2]=[B_0,\phi(X)]\le\phi(X')$, which is nontrivial because $C_B(J_2)=U$.
     - Case $s\notin Y_N$: $D_sB_0=(2+T)TB_0\le\langle z\rangle$.
     - Case $s\in Y_N$: I checked that §8.2 up to (10) uses only the following:
       - $TB\le B_0$, from $J'\le\phi(X)$ and $B\cap CB_0=B_0$;
       - $B/B_0$ an elementary plane, dual to $Y_M/X\le H/X$, which is elementary by §7;
       - $\ell\in Y_N\cap L$, which exists because $Y_N\le J_2$;
       - $C_B(L)=U$;
       - $g^2\in X$ centralizing $B$;
       - $I$ elementary;
       - the orbit-4 rule from §2.

       None of these needs $X$ abelian or an extension of $\phi$ to $M$, so $Ge_0=z$ follows. **Correct.**
   - $d\ne z$: otherwise every allowed map fixes $d$ and $X'$ descends. **Correct.**
   - **$V_N=UW$:**
     - $V_{G_v}=U$, and $[U,G_v]\le\langle z\rangle$ because commutation with $u$ is a homomorphism into $\langle z\rangle$. It is nontrivial because $G_v\simeq N$.
     - So $\mathrm{Aut}(N)$ and every line comparison fix $z$.
     - Every kernel map is $\alpha f$ with $\alpha\in\mathrm{Aut}(N)$, so every allowed map sends $d\mapsto z\ne d$. Hence all allowed maps are gaps.
     - With $T(X)\le E$ we get $\phi^{-1}(u)\in E$, so $\phi(X)\le C_J(u)=J_2$. Then $\rho\le 8$ and $p=4$ for all maps.
     - This contradicts the map with $p\ge8$ that item 3 requires.
     - **Correct.** It closes $a=e=4$, $[X:E]=4$, $V_N=UW$, $T(X)\le E$ in the confined cell.

## 4. Minor issues (no effect on validity)

- The reuse for $s\in Y_N$ ("use §8.2 through (10)") is too terse. The list of hypotheses in item 5 above should be written into the draft.
- "$[C_0,Y_M^*]=\phi^{-1}(X')$" and the statement that line comparisons permute $\{d,z\}$ are given only as sketches. They are **not** used in any closure and should be labelled as constraints.
- In §8.5 the descent of $X'$ and of $\langle d\rangle$ should cite the descent fact explicitly, as §7 does for $Q$.
- The summary says "$T(D)\le X$" but §5 proves the condition with $T(L)$. Make the wording consistent.

## 5. Disposition

**Closed (recordable sub-branches):**

- μ=1 Equal-line and μ=1 Double, in both EM-ker-conf and EM-ker-mov;
- μ=1 with $T(L)\le X$;
- FULL $a=e=4$ with $X$ abelian;
- $a=e=4$, $[X:E]=4$, $V_N=UW$, $T(X)\le E$, in the confined cell.

**Still open (leaf not closed):**

- EM-ker-conf (C) / EM-ker-mov (M) × {line, plane, double}, with the filters of draft §9:
  - for C: $\delta\ge4$, some $\rho\ge8$, and the §7 one-step map;
  - at $a=e=4$, $X$ must be nonabelian;
  - for M at μ=1, only the plane row survives, with $T(L)\not\le X$.
