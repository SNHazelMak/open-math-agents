# Review of `S3/proof_gpt63astra_r1.md` (independent verifier, round 1)

**Verdict: gap** — sound as far as it goes, but it does not prove or refute S3.

**Target lemma (S3, from `../plan.md`):** the empty diagram $1$ lies in the $\mathbb Q(i)$-span $\mathcal R$ of the formal relations S1.1, S1.2 and S2.

## 1. What the document claims

The document says plainly that it is **"Status: open"**. It gives no finite certificate showing $1\in\mathcal R$. It also gives no point of the complexified system (1), which would show $1\notin\mathcal R$. So it does not settle S3 either way. The verdict "accept" does not apply, and neither does "refuted". The question left is whether the partial results it labels **proved** are correct. I found no error in them, so the verdict is **gap** and not **wrong**.

## 2. Scripts

- The proof says it uses no computation and cites no script. I checked that no step relies on a computation.
- `S3/complex_search.py` is in the directory but is **not cited**. It is a **numerical** L-BFGS search for a point of (1). While I was reviewing, the files `complex_best_pair.npy`, `small_controls.py` and `control_pair_n*_d2.npy` appeared in this folder. They were written by a concurrent process and are not cited by the proof. I tested `complex_best_pair.npy` directly (NUMERICAL): for $(X,Y)$ = its two arrays, the largest entry error of $256\,F_C(X)^{\mathsf T}F_C(Y)-I$ over the 35 cuts lies between 0.42 and 0.47. So it is **not** a point of (1) and does not refute S3. None of these files is evidence for or against S3 or C3, and none affects this review.
- My own checks are in `review_checks_gpt63astra_r1.py`, with output in `review_checks_gpt63astra_r1.out`. The result is **ALL PASS**. Every check is exact unless it is marked NUMERICAL.

## 3. Step-by-step check

**§1, S1 confluence modulo turns (proved; I accept it).** This is a Newman/diamond-lemma argument: sewing removes two vertices each time, so the rewriting terminates.

- **Disjoint pairs:** the two sewings commute. Sewing all available straight wires is consistent, because each extra identity wire gives a loop worth $4$, which offsets the extra factor $4^{-1}$.
- **Two pairs sharing a vertex:** each pair has exactly four wires and the two wire sets are complementary. I re-derived that both sewing orders give the same vertex, with external wires at the same sites, and the same factor $4^{-4}$.
- **Same pair with two different relative turns:**
  - Exact check: $\pi^a$ has no fixed points for $a\not\equiv0 \pmod 4$.
  - Exact check: $e_{r+4}=1-e_r$.
  - So the two aligned sets are disjoint, and each has exactly four wires.
  - Exact check: on every cycle of $\pi^a$ ($1\le a\le7$) the total toggle parity is odd. A $D$-loop therefore appears and the term is $0$.
  - The proof states the toggle count as $a/\gcd(4,a)$, counted with multiplicity along the circuit. Only its parity is used, and I confirmed the parity for every cycle.
- **Equal turns on a sewn pair:** the phases $\mu^r\bar\mu^r$ cancel, and the toggles cancel in pairs.

The empty diagram has trivial stabiliser, so it survives. Hence $1\notin\mathcal R_1$ at the literal value $4$. This strengthens the plan's barrier, which treated the loop value as a free dimension $d$. The proof is terse but complete in its essentials.

**§2, obstruction to a single S2 insertion (proved; I accept it as a necessary condition).**

- **Pruning:** I checked it. $DE_\varepsilon=E_\varepsilon D=\varepsilon E_\varepsilon$ holds. Closing a strand of the rank-two alternator gives $\operatorname{tr}E_\varepsilon-2=0$, which is formal under the S1 loop rules and $E_\varepsilon^2=E_\varepsilon$.
- **Dichotomy:** since $x,y\le3$ and $m\le3$, $x+y+m\ge7$ forces one count to reach $4$ with an opposite $D$ wire. Otherwise the marks can be distributed so that the term stays terminal.
- **Charge-two coincidence:** the sign of the full port matching is invariant under vertex permutations and turns. Exact check: $\pi$ is even on the 8 ports. Each elementary turn toggles two labels. A vanishing sum of fourth roots of unity that contains $1$ must also contain $-1$.
- **The excluded family:** the charge is a sum over a perfect matching of $r_v-r_w\equiv0$, which I verified.

The scope is limited, and the document says so itself. It is only a necessary condition for **one** insertion, and it does not rule out combinations of several generators.

**§3, the exact meaning of $\mathcal R$ (proved; I accept it).** The theorem says $1\in\mathcal R$ if and only if (1) has no complex point $(X,Y)$, with $Y$ independent of $X$ (no conjugation).

- **"If" direction:** evaluation at a point is immediate.
- **Converse:** I checked the following ingredients.
  - Weak Nullstellensatz, via a countable-dimension argument.
  - Averaging to invariant multipliers, using the minimum-norm preimage under the compact group $K$. $T$ commutes with $K$.
  - First and second fundamental theorems for $U(2)\times U(2)$ in the sign basis. As an exact check, for $k\le6$ the 321-avoiding permutations number the Catalan number and have the same rank as all of $S_k$ acting on $(\mathbb C^2)^{\otimes k}$.
  - Contractions of the flat and turn equations are S1.1 and S1.2 instances.
  - Polarisation from polynomials to multilinear functionals.
  - Rational descent from $\mathbb C$ to $\mathbb Q(i)$.
- **Two refinements:** the cycle-preserving calculus and the homogeneous $b^n\in J$ version are both plausible and adequately argued.
- **Transport of S2 across the cycle cut:** I checked the antisymmetry of 257 bundles of dimension 256, and that a 257-cycle is even. I checked the step from $Q^2=Q$ and $\operatorname{tr}Q=0$ to $Q=0$ formally, and $\operatorname{tr}P=4(8-12+4)/6=0$. I also checked $LM$ and $ML$: they are identities by cycle-cut sewing, with factor $16\cdot16\cdot4^{-4}=1$.

This is the most valuable part. It shows that S3 is **equivalent** to the absence of complexified AME pairs in the sector. S3 may therefore be strictly stronger than C3: a complex point of (1) would refute S3 without giving a physical AME state. The document notes this correctly.

**§4, one-tensor form and finite determinant-ratio spectrum (proved; I accept it).**

- NUMERICAL sanity check: $d\log\det F$ has coefficient array $F^{-\mathsf T}$, as claimed.
- The dual turn equation follows from uniqueness of $Y$ and from the invariance of the family of cut equations under $T$.
- The finiteness argument works over $\mathbb C(t)$: a derivation extended to a finite separable extension, plus the chain rule, gives $t'=0$, which is a contradiction. The argument is correct.

**§5, qubit-splitting Schmidt-rank bound (proved; I accept it).**

- The Krawtchouk coefficients were recomputed exactly, and they give the four stated inequalities.
- The combinations $L_1+L_2$, $3(L_2+L_3)+L_4$ and $L_1+L_4/3$ were verified exactly. They give $d\le3$, $8a\le84+4d$, and $256\operatorname{tr}\rho^2\le28+\tfrac43(a+d)\le48$.
- A NUMERICAL LP cross-check shows that 48 is attained under these four inequalities alone, at $(a,b,c,d)=(12,20,12,3)$. So the bound is tight for this system.
- The conclusions follow: rank at least $\lceil 16/3\rceil=6$, and the overlap bound $\sqrt{3s/16}$ by Cauchy–Schwarz.
- The bound is a physical exclusion. It is not about S3 itself.

## 4. Hidden hypotheses or scope problems

There are no hidden hypotheses. The document makes no claim beyond what it proves. It does not overstate §2 or §5 as progress on S3 or C3.

## 5. What would close S3

S3 needs one of two things:

- an explicit $\mathbb Q(i)$ certificate; by §3 this exists if and only if (1) is infeasible, possibly at a high copy number;
- an exact point of the complexified system (1), which would refute S3 but not C3.

Neither is supplied.
