# Review of `S2/proof_gpt63astra_r1.md` (verifier: gpt63astra, round 1)

**Verdict: accept.** The proof establishes S2 exactly as stated in `../plan.md`. It adds no hypotheses beyond local wire dimension four and $D=\operatorname{diag}(1,1,-1,-1)$ on the marked wires. The extra "sharpness" section is also correct, and I verified it independently with exact computation. Neither part proves S3 or C3, and the proof says so.

## Scope check

- **Target statement** (plan, S2): mark three distinct identity wires $u_j\to v_j$, fix one $\varepsilon$, rewire $u_j\to v_{\sigma(j)}$ with label $E_\varepsilon=(I+\varepsilon D)/2$, take the signed sum over $S_3$, and expand into $I,D$ labels. The resulting 48-term formal combination should evaluate to zero for every tensor $\psi$. The proof's boxed identity, with prefactor $1/8$ and signs $\operatorname{sgn}\sigma\,\varepsilon^{|b|}$, is exactly this expansion.
- **Hidden hypotheses:** none. The proof uses no flatness, AME condition, $T$-eigencharacter or properties of $\psi$. Unmarked wires may carry arbitrary labels and may close any loops, because all of that is absorbed into $B(x,y)$.
- **Conventions:**
  1. The proof indexes labels by source, whereas the plan places them on edges. This makes no difference: relabelling $b\mapsto b\circ\sigma^{-1}$ preserves $\varepsilon^{|b|}$, and after summing over $b$ each edge carries $E_\varepsilon$ anyway.
  2. Edge orientation (ket→bra, bra→ket, or other) is immaterial because $D$ and $E_\varepsilon$ are diagonal, hence symmetric.
  3. Multiplicity is stated correctly: the identity counts all 48 summands even when some closed diagrams coincide. The plan says "at most 48".

## Step-by-step check (all **proved**, elementary)

1. Summing over $b_j\in\{0,1\}$ with weight $\varepsilon^{b_j}/2$ turns the label $D^{b_j}$ into $(I+\varepsilon D)/2=E_\varepsilon$. ✔
2. With the six exposed indices fixed, the evaluation factors as $B(x,y)\cdot\prod_j (E_\varepsilon)_{y_{\sigma(j)},x_j}$. Here $B$ is independent of $(\sigma,b)$, since the unmarked part of the network is unchanged. This holds by multilinearity of the contraction in the edge matrices. ✔
3. Let $M_{kj}=(E_\varepsilon)_{y_k,x_j}$. Then $\sum_\sigma\operatorname{sgn}\sigma\prod_j M_{\sigma(j),j}=\det M$ by the Leibniz formula. ✔
4. Since $M=Y^{\mathsf T}E_\varepsilon X$, we have $\operatorname{rank}M\le\operatorname{rank}E_\varepsilon=2<3$, so $\det M=0$ pointwise. Summing against $B$ gives zero. ✔ I attempted a falsification: repeated ports, repeated indices and contractions with mixed orientation all remain covered, because the argument is pointwise in $(x,y)$.
5. **Sharpness (open wires).**
   - The basis change $\{I,D\}\leftrightarrow\{E_+,E_-\}$ is invertible.
   - For mixed sign patterns, one sign occurs twice and the other once, and each sign class has two indices. So distinct indices exist, the six outputs are distinct basis vectors, and all coefficients vanish.
   - For constant patterns, the stabilizer of an input with exactly one repeated pair $\{j,j'\}$ is $\{1,\tau\}$. This gives $c_{\sigma\tau}=-c_\sigma$, and therefore alternation.
   - Hence the kernel has dimension exactly two, and the dimension is the same over $\mathbb Q$ and $\mathbb Q(i)$. ✔

## Computations re-run

The proof cites no scripts. For an independent check I ran the following.

- **`check_s2_claudeopus55_r1.py`** (existing file in this folder; re-run, output not separately saved). Part A, computer-assisted exact: the $64\times64$ operator $\sum_\sigma\operatorname{sgn}\sigma\,P_\sigma E_\varepsilon^{\otimes3}$ and its 48-term expansion are identically $0$ for $\varepsilon=\pm1$. In the controls, $I$ gives 144 nonzero entries and a rank-3 projector gives 36. Part B, numerical only: random 2-ket/2-bra closed diagrams give $|\text{sum}|/\max|\text{term}|\le4.8\times10^{-15}$. PASS.
- **`verify_s2_gpt63astra_r1_review.py`**, with output in `verify_s2_gpt63astra_r1_review.out` (computer-assisted exact, sympy over $\mathbb Q$).
  - The 48 formal maps $C_{\sigma,b}$ span a space of rank 46, so the kernel has dimension 2.
  - Both claimed $\varepsilon=\pm1$ relations give the zero map and span the exact nullspace.
  - The plan's normalization control $4^{-3}(2^3-3\cdot2^2+2\cdot2)=0$ checks.

## Minor remarks (not gaps)

- Calling the two relations "all universal linear relations" correctly limits the claim to open wires. The proof explicitly makes no claim about cancellations after sewing.
- The proof justifies "Proved" without computation, and the labels are appropriate.
