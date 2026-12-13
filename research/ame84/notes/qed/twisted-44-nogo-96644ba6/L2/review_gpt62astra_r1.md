# Review of L2 (`proof_gpt62astra_r1.md`), verifier round 1

**Verdict: accept.** The proof establishes exactly the stated lemma: (i) unit vectors in $V_\mu$ that are flat on the cycle cut $0246|1357$ are in bijection with $U=16F_A(\psi)$ whose eight blocks $U_j:H_j\to H_{j+m}$ are unitary; (ii) such a vector is AME if and only if $\operatorname{tr}(U^\dagger PUQ^{\mathsf T})=0$ for all nonidentity Pauli strings $P$ and $Q$ supported in $C\cap A$ and $C\cap B$, for each of the twelve listed cuts $C$. The only extra input is L1 (block rule and $\dim H_j=32$). L1 is proved separately, and I re-checked it numerically below. I found no hidden hypothesis and no error. All claims are for every $m$, including $m=6$ ($\mu=-i$).

## Step-by-step check

1. **Convention.** `36426e0b…/draft_1.md` §1 says "site $j$ moves to $\pi(j)$", followed by $D$ at sites 0 and 1. With $A=(0,4,2,6)$ and $B=(1,3,7,5)$ this gives $R|x_0x_1x_2x_3\rangle=d(x_3)|x_3x_0x_1x_2\rangle$ on each half, so $T=R\otimes R$. **Numerical check:** in my script $\|F(T\psi)-RFR^{\mathsf T}\|=0$ exactly for a random $\psi$, using $T$ built directly from the problem's definition. The script also confirms $R^4=D^{\otimes4}$, $R^8=I$, and $\dim H_j=32$ for all $j$.
2. **§1, block unitarity (proved, correct).** Two facts give this:
   - $\rho_A=FF^\dagger$, so flatness on $A|B$ is $UU^\dagger=I$.
   - $RF=\mu FR$ (from $RFR^{\mathsf T}=\mu F$ and $R^{\mathsf T}=R^{-1}$) is equivalent to $UH_j\subseteq H_{j+m}$.

   A unitary $U$ maps $H_j$ isometrically into $H_{j+m}$, and this map is onto because both spaces have dimension 32. Conversely, blockwise unitaries assemble into a unitary because the $H_j$ form orthogonal decompositions of both halves. The norm check is $\operatorname{tr}(U^\dagger U)/256=1$, so this is a bijection of vectors. **Numerical check:** for $m=6,2,0,1$, a random block-unitary $U$ gives $|\psi|=1$, $\|T\psi-\mu\psi\|\sim10^{-15}$ and $e_{0246}\sim10^{-15}$. Re-flattening recovers $U$ with no off-block component.
3. **§2, Pauli reduction (proved, correct).**
   - The coefficient matrix of $(P\otimes Q)\psi$ is $PFQ^{\mathsf T}$, so $r=\operatorname{tr}(F^\dagger PFQ^{\mathsf T})=\operatorname{tr}(U^\dagger PUQ^{\mathsf T})/256$.
   - Terms with one identity factor vanish by $U^\dagger U=UU^\dagger=I$ and tracelessness.
   - The labels $\{I,X,Y,Z\}^{\otimes2}$ per site give an orthogonal Hermitian basis on $C$ with $\operatorname{tr}(SS')=256\,\delta_{SS'}$.
   - Hence $e_C^2=256\|\rho_C-I/256\|_F^2=\sum_{S\ne I}|r|^2$. The normalisation is correct.
   - "Supported" correctly means *contained in*.

   **Numerical check, independent route:** I enumerated every Pauli pair explicitly with site-Pauli contractions, for all twelve representatives at $m=6$ and $m=0$. The mixed sum equals the directly computed $e_C^2$ to $\le1.1\times10^{-15}$. The one-sided sums are $\le10^{-31}$.
4. **§3, invariance (proved, correct).** $T$ is a permutation followed by local gates, so $\rho_{\pi(C)}$ is a local-unitary conjugate of the relabelled $\rho_C$. Complements have equal Schmidt spectra and equal dimension (256). **Numerical check:** for random flat and non-flat eigenvectors and all four tested characters, $\max|e_C-e_{C^c}|$ and $\max|e_C-e_{\pi C}|$ over all 35 cuts are $\le3.3\times10^{-16}$.
5. **Orbit census (computer-assisted exact, correct).**
   - **Re-run of the cited script:** `check_orbits_gpt62astra_r1.py` reproduces `check_orbits_gpt62astra_r1.out` byte for byte. Its loop logic is sound: it checks closure and disjointness, and that the union equals all 35 cuts.
   - **Independent recomputation:** my script finds 13 orbits from the fixed-point counts $[35,3,11,3]$ and Burnside's lemma: $(35+3+11+3)/4=13$. This agrees with the plan's hand count.
   - The minimal-lexicographic representatives are exactly the listed twelve plus $0246$, and they agree with `..\survey_checks.out`.
   - The cut $0246$ is flat by §1, and it has no mixed pairs, so the conditions on it are vacuous.

## Minor remarks (not gaps)

- For a Pauli string, $Q^{\mathsf T}=\pm Q$, so the condition is equivalent to $\operatorname{tr}(U^\dagger PUQ)=0$. The proof's insistence on a computational-basis transpose is correct, but it does not matter for vanishing.
- As the proof says, the lemma is a reformulation only. It proves no infeasibility, which remains L3.

## Replay

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B .\check_orbits_gpt62astra_r1.py      # matches .out exactly
& $py -B .\review_checks_gpt62astra_r1.py     # output: review_checks_gpt62astra_r1.out (numerical, float64, seed 20261212)
```
