# Review of `proof_gpt62astra_r1.md` (lemma C1)

**Verdict: accept.** The proof shows C1 exactly as stated. The full mixed Pauli system for \(\mu=-i\) on the block-unitary slice is feasible if and only if some real point of the reviewed 8,177-coordinate gauge satisfies all of the following:

- \(3840/17\le\operatorname{tr}H^2\le65280\);
- \(V(I-iH)=I+iH\) for some \(V\) in the complex centralizer of \(R\);
- all 299,140 retained traces \(q_w(U_0V)\) vanish.

No hidden hypothesis enters. Both shell inequalities are needed only in the forward direction. The reverse direction uses only the Cayley relation and the retained zeros. The proof correctly says that it does **not** settle L3 (C3 remains open).

## What I re-ran (all exit 0, outputs identical to the recorded ones)

| Script | Rerun output (in this folder) | Result |
|---|---|---|
| `verify_gpt62astra_r1.py` | `review_rerun_verify_gpt62astra_r1.out` | identical to `verify_gpt62astra_r1.out`; label **sets** of `pauli_rows.cut_rows` and `review_1_checks.rows_for` agree on all 12 representatives; 765,900 / 382,956 / 382,732; union 299,140; gauge rank 15, pivot determinant 65,536 (both implementations) |
| `../../../aletheia/d92ee5fb-…/pauli_rows.py` | `review_rerun_pauli_rows.out` | identical to `pauli_rows.out` |
| `…/cayley.py` | `review_rerun_cayley.out` | identical to `cayley.out` (gauge, reference covariance, rank-one 0127 tile, Gaussian/Walsh row evaluator, Y-sign probe) |
| `…/review_1_checks.py` | `review_rerun_review_1_checks.out` | PASS (census for all 4,096 orientations, independent gauge, control) |

## Independent falsification probes (numerical; `review_checks_gpt62astra_r1.py` / `.out`)

These are double-precision sanity checks of conventions, **not** part of the proof.

1. I built the literal physical \(R=D_0P\) from scratch: each site moves to the next position, then a sign is taken from the destination-0 high bit. After high-bit Hadamards it equals the orbit permutation of `cayley.frame`. Then \(U_0R=iRU_0\). For a random Hermitian centralizer \(H\), \(U=\mathrm{Hd}\,U_0(I+iH)(I-iH)^{-1}\mathrm{Hd}\) is unitary and satisfies \(R U R^{-1}=-iU\) in the literal basis.
2. I checked the coordinate form of \(V(I-iH)=I+iH\) in §4 (index \(d-e\bmod 8\)) on sampled triples, with error \(2.5\times10^{-15}\).
3. On 40 random retained labels, \(q_w\) evaluated in the Hadamard basis, with the transported factors and the transpose on \(B\), equals \(\pm256\) times the literal physical expectation \(\langle\psi|i^{|x\cap z|}X^xZ^z|\psi\rangle\).
4. I sampled 720 original L2 tests (60 per cut) on a random slice unitary:
   - labels that anticommute with \(Z^g\) vanish;
   - all labels in a \(T\)-rotation / \(Z^g\)-multiplication orbit have equal modulus;
   - every surviving test has its least orbit label in \(W\).

   This tests the physical claims of §1 independently of either sign-bookkeeping implementation.
5. The 15 gauge rows of `cayley.gauge`, multiplied by \(-4\), equal the finite-difference first variations of \(\log|\det(I+V)|\). This holds for the right actions \(V\mapsto Ve^{itG}\) and the left actions \(V\mapsto U_0^\dagger e^{itG}U_0V\), with collective generators \(G\) commuting with \(X_{\rm high}\) and \(R\). The rows also equal \(-\tfrac12\operatorname{tr}(HG)\) and \(-\tfrac12\operatorname{tr}(H\,U_0^\dagger GU_0)\); the discrepancy is below \(10^{-7}\). So the linear gauge is exactly the stationarity condition used in §2, including the direction of the left conjugation.

## Step-by-step audit

- **§1 (row reduction).** This step is correct. I checked the following:
  - \(T^4=Z^g\) because \(R^4=D^{\otimes4}\), and \((-i)^4=1\).
  - Anticommuting labels vanish.
  - For commuting labels, \(PZ^g\) is Hermitian up to \(\pm1\), with the stated sign.
  - \(T\)-conjugation gives \(-1\) per high \(X\) bit arriving at destination 0, because \(D=Z_{\rm high}\) anticommutes with \(X_{\rm high}\) and \(Y_{\rm high}\).
  - Opposite signs at the same label force zero.
  - One-sided labels vanish by cycle flatness.
  - The identity cannot be reached.

  For soundness, only two facts are needed: every original test is either automatically zero or equal up to sign to a member of \(W\), and every member of \(W\) is equal up to sign to an original test. Both hold, and nothing requires completeness of the relations. The claim compares label sets exactly across two implementations.
- **§2 (gauge).** This step is correct.
  - The repeated on-site gates \(K^{\otimes4}\) with \([K,X_{\rm high}]=0\) commute with \(R\), so they preserve the sector. They are local on \(A\) and, through \(M^{\mathsf T}=(K^{\mathsf T})^{\otimes4}\), on \(B\), so they preserve the flatness of every cut. Hence they preserve L2 feasibility. (For cycle-flat states, the L2 equations of a cut are equivalent to flatness of that cut.)
  - The orbit is compact. It contains every global phase, and \(\det(I+zV)\) has constant term 1, so the maximum is positive.
  - Hence \(H\) is finite, Hermitian and in the centralizer, and \((I+V)^{-1}V=(I+iH)/2\) gives the 15 linear rows.
  - I rechecked that \(R(u,v)=(sv,u)\), that \(U_0R=iRU_0\) follows from \(e(sv)=e(v)+1\) and \(fs=sf\), and that \(U_0\) is a product across physical 0127 (even positions \(\{0,2\}\subset A\), \(\{1,7\}\subset B\)).
  - Pivot solving is a bijection between the gauge hyperplane and the 8,177 free coordinates. No freeness of the group action is assumed.
- **§3 (shell).** This step is correct.
  - **Upper bound.** \(p\) is real with integer frequencies \(\le n/2\) because \(n\) is even, and \(|p|\le1\) by maximality over phases. From \(p'(0)=0\) and \((\log p)''(0)=-\sum(1+h_j^2)/4\) we get \(-p''(0)=(n+\operatorname{tr}H^2)/4=P'(1)\).
  - The Lagrange/Chebyshev bound \(P'(1)\le d^2\) is Markov's inequality at the endpoint. The sign count of \(\ell_k'(1)\) is right. This gives \(\operatorname{tr}H^2\le n^2-n=65280\) at the chosen representative.
  - **Lower bound.** \(\langle\psi_0,\psi\rangle=\operatorname{tr}V/n\), with modulus \(\le1/16\) when 0127 is flat (projection onto the \(C\)-factor of the product reference). Jensen applied to the concave function \(s/(1+s)\) gives \(\operatorname{Re}\operatorname{tr}V/n\ge(1-r)/(1+r)\), hence \(r\ge15/17\).
  - Both bounds hold at the same maximizing representative, which is the one the forward direction needs.
- **§4 (lift and converse).** This step is correct.
  - The centralizer of a permutation whose orbits all have length 8 is exactly \(V_{(a,t),(b,t+d)}=v_{abd}\).
  - The coordinate equation is right (probe 2).
  - \(q_w\) is a Hermitian–Hermitian trace, so it is real. Its Gaussian-integer data then give rational real coefficients: a \(\mathbb Q(i)\)-polynomial that is real-valued on \(\mathbb R^N\) has real coefficients.
  - **Reverse direction.** \(I-iH\) is invertible on real points. This forces the unique Cayley unitary \(V\), which lies in the centralizer. Then \(U_0V\) is in the slice, and §1 upgrades the retained zeros to all L2 zeros.
  - Undoing the Hadamards preserves the sector and every cut (probe 1).

## Minor remarks (no effect on the verdict)

- The endpoint Lagrange argument is A. A. Markov's inequality. A citation would be appropriate (e.g. A. A. Markov, *Zap. Imp. Akad. Nauk* 62 (1889), 1–24; or Borwein–Erdélyi, *Polynomials and Polynomial Inequalities*, Springer GTM 161, 1995, §5.1). The self-contained proof given is nevertheless complete.
- In §4, "real by cyclicity and Hermiticity … hence has rational real coefficients" compresses the step from real-valued to real coefficients. The step is valid as noted above.
- `plan.md`'s extension of C1 to subsets \(I\) of whole orbits containing 0127 is **not** part of this lemma, and this proof file does not claim it. I did not review it here.

**Scope:** C1 is accepted as an equivalence only. Neither an infeasibility certificate nor a common zero is supplied, so L3 remains open pending C3.
