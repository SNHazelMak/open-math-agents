# Review of `L1/proof_gpt63astra_r1.md` (verifier r1)

**Verdict: accept.** I found no errors. The proof establishes the L1 lemma as stated, without extra hypotheses: it proves both three-copy positivity families, reproduces Pandya's exact AME(15,3) contradiction $-775168/729$, and verifies the AME(4,3), AME(6,4) and AME(8,5) controls with exact arithmetic. It also says correctly that this does not decide AME(8,4).

Source checked against: P. Pandya, arXiv:2612.37243v1 (submitted 22 Dec 2026), §3.1 Lemma 1, §§3.2–3.3, Appendix A (transposed rows), Appendix B. I used the locally saved text and abstract, and the ancillary `witness15.json`, which I read only as data.

## 1. Re-runs (computer-assisted exact)

- `replay_gpt63astra_r1.py` re-run with the stated interpreter (`-I -B -u`, about 22 s). The output is **byte-identical** to `replay_gpt63astra_r1.out` (0 differing lines) and ends with `PASS`. This also runs `../check_baseline.py::control15`.
- The 16 table rows agree with `witness15.json`. I checked $(a,b,c,m)$, each $j$ list, the signs $(-1)^{b+c}$ for $u_j\pm u_{m-j}$, and the multipliers. The factored polynomial's coefficients are the stated integer multiples of the table multipliers: $2\cdot278096=556192$, $6\cdot688688$, $5\cdot1301300$, $8\cdot5050188$, $243\cdot49868=12\cdot1009827$, $243\cdot36361=8835723$, and so on.
- Two separate expansions give the same results. One is the archive-row contraction in `check_baseline`; the other is the factored Appendix B form in `replay`. They agree on 448 orbits, of which 377 are fixed and 71 free. In both, the 34 nonzero free coefficients cancel exactly and all have $k=8$. Both give the constants $-162437100831360$ and $162421843199616$, whose sum is $-15257631744/3^{15}=-775168/729$. This matches Pandya §3.3.

## 2. New independent checks (scripts and outputs saved here)

**`verify_review_gpt63astra_r1.py` → `.out`, PASS (about 98 s).**

(a) **Letter convention.** With $|i_1i_2i_3\rangle\mapsto|i_{g^{-1}(1)}i_{g^{-1}(2)}i_{g^{-1}(3)}\rangle$, the map $g\mapsto P(g)$ is a homomorphism. The replay's `PERM` table equals $g^{-1}$ for $(e,r,r^2,s,rs,r^2s)$. The matrices $\pi(r)=\mathrm{diag}(\omega,\omega^2)$ and $\pi(s)=\sigma_x$ form a representation of $S_3$, checked in exact $\mathbb Z[\omega]$ arithmetic.

(b) **Local positivity, exact $LDL^T$ in rationals, for $d=2,3,4,5$.** We have $X^2=6X$ and $Y^2=6Y$, and $X,Y\succeq0$. After transposing replica 3, $\Gamma X'$, $\Gamma Y'$ and $\Gamma M'$ (the $2d^3$ block matrix) are symmetric and PSD. The singlet-contracted $\Gamma\Delta'$ is PSD for $d\le3$. The untransposed $M'$ is **not** PSD, so the transpose is essential, consistent with the proof. These checks confirm the operator identities in §2 independently of the $V_\pm$ algebra.

(c) **Lemma 1 / Eq. (1) by brute force.** All $6^4$ words were evaluated directly on $\psi^{\otimes3}$ for the AME(4,3) code state. The site-averaged values match $d^{-k-\min(h,n-h)}$ on all 10 orbits.

(d) **Evaluation machinery against direct contraction.** For $n=4$, $d=3$ there are 126 entries $(a,b,c,m,u_i,u_j)$ in each family. I built $Q=X^aY^b\Delta^c\,u_i^\dagger M^{\otimes m}u_j$ operator by operator and averaged it over all 24 site permutations.
- **Ordinary family:** evaluated on $\psi^{\otimes3}$.
- **Transposed family:** I transposed the local operators to get $\Gamma Q'$ and evaluated it on $\tfrac12(\rho\rho\bar\rho+\bar\rho\bar\rho\rho)$.

In both families this equals `check_baseline.expand_degree`/`raw` with the Lemma 1 values, to within $10^{-9}$. The values themselves are exact. This directly checks the support-count formula, the binomial expansion of $\Delta^c$, the doubled-real-part phase bookkeeping, the orbit canonicalisation, and the identity $L(Q')=\mathrm{Tr}(\Gamma\sigma\,\mathcal A(\Gamma Q'))$.

**`verify_graph_moment_review_r1.py` → `.out`, PASS.** The replay's `graph_moment` uses translation reduction, a congruence diagonalisation over $\mathbb F_5$ (including the branch with no diagonal pivot), and Gauss sums $\pm\sqrt5$. It matches brute-force contraction on all 216 words for four $n=3$, $d=5$ graph states, including graphs that force the no-diagonal branch.

## 3. Step-by-step mathematical audit (proved)

- **§1 symmetry.** Left and right multiplication give 36 distinct maps, because the centre of $S_3$ is trivial. Inversion is not among them, since a map fixing $e$ would be a conjugation, which is an automorphism. Together they generate a group of order $72=|S_3\times S_3\rtimes\mathbb Z_2|$, so orbits are unordered pairs of sorted triples. This is correct.
- **§1 formula (1).** Letters $e$ and $s$ fix replica 3. On the $k$ sites where replica 3 moves, $\rho_K=I/d^k$ requires $k\le\lfloor n/2\rfloor$. Tracing replica 3 sends 3-cycles to the swap and $(13),(23)$ to the identity. The swaps then give $\mathrm{Tr}\rho_H^2=d^{-\min(h,n-h)}$. The same holds for $\bar\psi$. This is correct, and it is also confirmed numerically in (c) above and per fixed orbit by the replay.
- **§2 positivity.** $\Gamma$ is self-adjoint for the trace pairing and commutes with $\mathcal A$, and $\Gamma\sigma\succeq0$. If $\Gamma Q\succeq0$, then $L(Q)=\mathrm{Tr}(\Gamma\sigma\,\mathcal A(\Gamma Q))\ge0$. The proof does not use any false claim that partial transpose preserves PSD. Products, singlet compression and $v^\dagger(\cdot)v$ preserve PSD, and $\Gamma$ factorises over sites. Since the operators are Hermitian, only real parts enter, so using real spans is legitimate. This is correct.
- **§3 certificate.** All 16 multipliers are positive. Every free orbit cancels between $O$ and $T$, and the fixed part sums to $-775168/729<0$. Together with §2 and (1), this gives an exact contradiction for AME(15,3). Correct (computer-assisted exact).
- **§4 controls.**
  - The $[4,2,3]_3$ code and the hexacode $[6,3,4]_4$ (with $\mathbb F_4$ multiplication checked) are verified MDS on every balanced cut, so the states are AME.
  - For the 8-qudit graph state, all 70 cross determinants are nonzero mod 5, which is the standard criterion for an AME graph state.
  - The code-moment normalisation $d^{-3k}\cdot d^k\cdot\text{count}=d^{-n}\text{count}$ is correct.
  - The `psd_rank` zero-pivot rule is sound: it can only fail on non-PSD input, never falsely accept.

  Because these states exist, passing every valid test is mathematically forced. The exact matrix checks therefore validate the implementation, which matches the proof's own framing.

## 4. Minor remarks (no effect on validity)

- The controls test only Pandya's Appendix A spans, not every vector $v$. The proof says so, and for existing states this is irrelevant.
- The note gives "22 December 2026" as the date; the arXiv abstract says "Submitted on 22 Dec 2026", so the two agree.
- Numpy appears only in my review scripts. The audited scripts use only the standard library, as claimed.
