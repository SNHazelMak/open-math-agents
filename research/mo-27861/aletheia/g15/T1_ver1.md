# T1 — Verifier 1 report

**Verdict: correct.** Every proof step was checked by hand. The screen was re-run
and passes. Three independent counter-checks (exact arithmetic enumeration and two
GAP scripts) also pass. No counterexample to any lemma was found.

## What was checked by hand (all OK)

- **§1.** I checked $Z(M\rtimes B)=M^B\times(Z(B)\cap C_B(M))$ and the
  fixed-point lemma. The transvection $\tau_{D,z}$ is an automorphism with
  $\mathrm{Fix}=D$ and displacement $\langle z\rangle$. Every maximal $D$
  meets $Z[2]$, and every $z$ lies in some maximal subgroup by
  noncyclicity. Fixing every hyperplane of $G/\Phi$ (dimension $\ge2$)
  gives a scalar, hence the identity.
  - $f$ is a homomorphism into $Z\cap\Phi$ that kills $Z[2]$.
  - The binomial bound $v_2\binom{2^j}{i}\ge j-i+1$ and the exponent
    bound $\exp f^i(G)\le2^{j-i+1}$ give $\alpha^{2^j}=1$, hence (1).
  - $d(X)=d(C)+d(B)\ge3$, and $d(U)\ge d(A)$ via a $B$-fixed central
    involution.
- **§2.**
  - The corrections $C\to W$ are automorphisms, and they form a subgroup
    meeting Inn trivially because they move $M$.
  - The $a=1$ split-module automorphism $\psi$ is a homomorphism. If it
    were inner, then $b\in Z(B)=W$ (here $W=Z(B)$ by §1), which forces
    $\theta=1$. Only the inners in $\mathrm{Inn}\cdot K$ preserve $M$, so
    $s\ge cw+1$.
  - The $e=2$ exclusion holds: $n-\ell$ is the number of $C_4$ factors,
    which is at most $w<cw+1$.
  - **Rank two:**
    - $U,W$ are cyclic and $A$ is cyclic.
    - $\ell=a+k$ and $s\le e-a$.
    - $U[2]\le[M,B]\le X'$.
    - There is no abelian direct factor. A $2^e$ factor would contradict
      (1). For a $2^k$ factor, the projection maps $U$ isomorphically onto
      it, but $X'$ goes to 1.
    - $T$ fixes $X'$, and hence $Z[2]$. For $a=1$ there is index $\ge2$:
      otherwise $Y=C_2^2\times\mathrm{Aut}X$ would have a $\mathrm{GL}_2(2)$
      automorphism.
    - $\psi$ fixes $Z$ pointwise. This gives $s\ge cw+2$ and so $e\ge4$.
    - Case $a=2,k=1,e=3$: we get $s=1$ and $C=C_2$, so
      $\mathrm{Aut}X=\mathrm{Inn}X\times C_2$, because central automorphisms
      commute with inners. Then $Y=Z[4]\times\mathrm{Inn}X\times C_2$ has
      $C_2^2$ as a direct factor, which is a contradiction.
- **§3.**
  - The cyclic direct factors have distinct orders.
  - $\delta\le r-1$ and $n-\delta\ge e+r-2$. The 2^e factor sits in $Z(H)$
    by (1).
  - The central-automorphism count (4):
    - The even-diagonal $D$-block is unitriangular mod squares.
    - $g$ commutes with inner automorphisms, so the Fitting decomposition
      $H=\ker g^j\times\mathrm{Im}\,g^j$ forces $g$ to be nilpotent.
    - So the map is injective.
  - The Hom count $\ge n+(d-1)r+L$ holds.
  - $T\cap\mathrm{Inn}\cong Z(I)$, which gives (5).
  - (6):
    - The $|I'|$ bound holds. Along each index-two step $K'=J'\cdot\mathrm{Im}(x-1)$,
      and the image has size at most $|J/Z(I)|$.
    - $x_1^{2^h}\in Z_2$, and $[x_1^{2^h},-]$ is a homomorphism with
      exponent at most $2^{b_2}$. So $x_1^{2^{h+b_2}}\in Z$.
- **§4.**
  - The predecessor of a minimum member has $|\mathrm{Aut}X|<|X|$. The
    class-two lemma (O2 §2, also Faudree) then gives class $\ge3$, so
    $v\ge2$.
  - I re-derived all constants: $r\ge4$ gives $\ge19$, and $r=3$ gives
    $13+3(d-3)+L+v$. For $r=2$ the bound is $e+2k+a+4+g+2(d-3)+L+v\ge12$,
    and it is $\ge13$ when $e=3$.
  - All six table rows have $h=1$ maximising the bound, and every row is
    incompatible.

## Findings

1. **(fixable, minor) Implicit "every member has a predecessor".** §1 applies the
   $F_A$ structure to $X$ and to $P$. §2 and (3) use that the successor $Y$ has a
   $2$-group $\mathrm{Aut}$. Both facts come from periodicity and D1(c)1, but
   only "This holds also for $P$" states this. One sentence fixes it.
2. **(cosmetic) Fitting lemma.** The nilpotence of $g$ is the Fitting
   decomposition for a normal endomorphism. The text's sketch is complete, but
   it should say that $g$ commutes with inner automorphisms because its image
   is central, which is what makes $\ker g^j$ and $\mathrm{Im}\,g^j$ normal.
3. **(cosmetic) Unneeded hypothesis.** In the $a=1$ strengthening, "since
   $\mathrm{Aut}X$ is a $2$-group" is not needed. Lagrange gives
   $|\langle\mathrm{Inn}K,\psi\rangle|\ge2|\mathrm{Inn}K|$.
4. **(cosmetic) Notation clashes.**
   - $g$ is both the 0/1 extra-index indicator and the map $H\to Z(H)$.
   - $D$ is both a maximal subgroup (§1) and the abelian direct factor (§3).
   - $Z$ is both $Z(X)$ and the $Z_i$ of D1.
5. **(cosmetic) Phrase "takes place inside".** In §2, "the preceding count …
   takes place inside the pointwise stabilizer" means
   $\langle\mathrm{Inn},K,\psi\rangle\le S=\mathrm{Stab}(Z[2])$ and
   $[\mathrm{Aut}X:S]\ge2$. It is correct, but it should be spelled out.
6. **(informational) The screen does not test the theorem.** No member below
   $2^{17}$ can exist, so the screen cannot test the theorem itself. It tests
   the general ingredients on inputs through order 128: (6), the Ω fixed by
   $Z(\mathrm{Aut})$, the central count, split ranks and the outer lower bound.
   It also tests the relaxed arithmetic. `T1Arithmetic` restricts
   $b_j\le3$, which relies on the proof's reduction $b_j<e$. My exact
   enumeration below covers that reduction too. The screen is a reasonable
   consistency check, and it is not a test of the main claim.
7. **(informational) The bound 17 is sharp for this method.** The exact
   enumeration finds feasible parameter sets at $q=17$, e.g.
   $e=3,\ A=C_2,\ Z=C_8\times C_2^2,\ d=3,\ \delta=1,\ v=2$. Pushing beyond
   $2^{17}$ needs new structural input, not better bookkeeping.

## Re-runs and counter-checks (GAP 4.16.1, all time-limited)

| Script | Output | Result |
|---|---|---|
| `T1_screen.g` (original, re-run) | `T1_ver1_screen_rerun.out` | **SCREEN PASS** (7m50s wall on a loaded machine) |
| `T1_ver1_arith.py` | `T1_ver1_arith.out` | exact Hom counts, every centre type (rank ≤ 6, $e\le8$), every distinct-order twist, $d\le6$, $b_j\le9$, every admissible $\delta$, $v\le11$: **minimum feasible $q$ is 17** (none ≤ 16) |
| `T1_ver1_struct.g` Part A | `T1_ver1_struct.out` | all noncyclic 2-groups of order 4–64, 4518 central automorphisms: fix $G/\Phi$ and $Z[2]$, $f(G)\le Z\cap\Phi$, $|\alpha|$ divides $\exp f(G)$. **0 failures** |
| `T1_ver1_struct_b.g` (Part B) | `T1_ver1_struct_b.out` | 325 independent builds of $F_A(P)$ for $P$ of order 8–64 with 2-group Aut and noncyclic centre, $A\in\{C_2,C_4,C_2\times C_4,C_8\}$: $Z=U\times W$, $d(X)=d(C)+d(B)$, $d(U)\ge d(A)$, $U[2]\le X'$ when $U$ is cyclic. For the 214 with $|X|\le2^{12}$: $|\mathrm{Out}X|\ge|\mathrm{Hom}(C,W)|$ (×2 for $C_2$), central automorphisms $\ge|\mathrm{Hom}(X_{ab},Z)|/2^\delta$ (2-group Aut), $|T\cap\mathrm{Inn}|=|Z(X/Z)|$. **STRUCT PASS** |
| `T1_ver1_q6.g` | `T1_ver1_q6.out` | (6) and the $|I'|$ bound on 6077 class-≥3 groups of order 256 (ids ≡ 1 mod 4) and 84 of order 512 (sparse): **0 failures** |

## Novelty

The result is not in the background list, which only gives per-member ≥ 256
(D1(c)4). It is not in the literature I know of. It is a genuine strengthening
of the (R2) branch.
