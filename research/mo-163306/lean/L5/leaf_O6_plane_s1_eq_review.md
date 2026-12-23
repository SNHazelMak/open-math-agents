# L5 adversarial review — `leaf_O6_plane_s1_eq`

**Verdict: minor.** Proposition T1 is complete, so its three closures may be adopted as written. Proposition T2 is true, but step 5 does not prove that \(y\) is odd; insert the two sentences below before adopting the image-2 sub-cell \(D\le H\). Section 3's claim that steps 3–5 do not use \(D\le H\) is false. The Case I/II split is still exhaustive from step 4 alone. The leaf is not closed. **`leaf_O6_plane_s1_eq` stays OPEN** and its `sorry` stays. No Lean change.

Do not adopt §6 as a theorem.

## 1. Mechanical screen

Reran `lean/L5/o6eq_norm.g` with GAP 4.16.1. Exit 0. Final line matches `o6eq_norm.out`:

`norm lemma: tested 4580 fails 0`

The unbound-global warning on `b` at line 18 is a parse-time warning. The lambda is evaluated immediately after `b := a^j`, and the run finished with zero failures. The screen covers abelian groups of order \(\le 64\) and one representative of each conjugacy class in a Sylow 2-subgroup of \(\mathrm{Aut}(E)\). It does not prove the norm lemma. The algebraic argument in §3 below does, uniformly, so the closures do not depend on the screen.

## 2. Sources and the do-not-cite lists

Used, and allowed:
- `Witness.overIso`: the three groups strictly between \(N\) and \(P\) are pairwise isomorphic. `Branch` extends `Safe`, which has `minimal`, so F4 applies. `planeEqual` is \(s=1\), equal weight, \(q\ge 4\), \(\mathrm{imageN}\in\{2,4\}\).
- L3 `leaf_O6_draft.md` §§1 and 8, accepted in `L3/leaf_O6_review.md`: \([u,t]\in R\setminus\{1\}\), the action \(z_i\lambda_i\), \([B,y]=Z\), \(H<N\), and parity well-defined when \(\mathrm{imageN}=2\).
- c4 H2.1 / F15: CD tops are characteristic, products of optimal coordinates are optimal, partners are mutual full centralizers. In equal weight, \(C_P(E)=A\), \(C_P(H)=B\), \(C_P(B)=H\), \(C_P(C)=H_M\).
- Lemma A (CONTEXT): an element outside \(K\) has order \(\ge 4\); every involution of \(P\) lies in \(K\).
- F4 (CASETREE, minimum witness): every \(G_i\setminus N\) contains an involution.
- Lemma C (L5 hints; short, rechecked): \(G_i\cong G_j\) and Lemma A give equal exterior involution counts, so all three lines carry them or none does. F4 already forces all three, so Lemma C is redundant for the closures below. It is allowed.
- Accepted L4b Lemmas 1–2 and Proposition 3, for the cell definitions and the already-closed cells E4a and E2a only. T1 does not use Proposition 3.

Not cited, and not used: c4 CJ1; the closing remark of c4 H2.10; c3 H8.4; c3 C8; c1 H4.3 and H1.4; the r12 steps listed in CONTEXT; the class-3 part of r8 Theorem 21; r11 Theorem 18; the unaudited order-8192 exclusion. F4's source column mentions H2.10, but the cited fact is the verified exterior-involution statement, not that remark.

## 3. Proposition T1 — accept

If \(H/A\) is cyclic then \(q=\mathrm{imageN}=4\). The write-up is complete.

1. \(H=A\langle h\rangle\), \(|H/A|=q\). \(E=Z(A)\) is abelian and normal in \(H\), so \(e\mapsto[e,h^j]\) is a homomorphism and \(|X_j|=[E:C_E(h^j)]\).
2. \(A\) centralizes \(E\), so \(C_E(h)=C_E(H)=E\cap C_P(H)=E\cap B\). Equal weight gives \(B\le E\), hence \(C_E(h)=B\) and \(|X_1|=q\).
3. **Norm lemma, algebraic.** \(X_{2j}=(1+\alpha^j)X_j\). If \(X_j\ne 1\), \(\langle\alpha^j\rangle\) is a 2-group on the nonzero \(\mathbb F_2\)-space \(\Omega_1(X_j)\), so it has a nonzero fixed vector. Thus \(\ker(1+\alpha^j)\) is nontrivial and \(|X_{2j}|\le|X_j|/2\). Induction gives \(|X_{2^k}|\le\max(1,q/2^k)\). The trivial-action case is included: then \(X_{2j}=X_j^2\), and \(|G^2|\le|G|/2\) for a nontrivial finite abelian 2-group.
4. Let \(j=\mathrm{imageN}\in\{2,4\}\). Then \(A\le L_N\) and \(H/L_N\) is a cyclic quotient of order \(j\). Since \(q\) is a 2-power and \(4\le q\), one has \(j\mid q\), so the kernel is \(\langle h^j A\rangle\) and \(h^j\in L_N\le D\). Thus \(Y=A\langle h^j\rangle\le D\) and \([Y:A]=q/j\).
5. \((Y,C_E(h^j))\) commutes in \(D\). Its weight is \(|A|\cdot(q/j)\cdot|E|/|X_j|\). Step 3 gives \(|X_j|\le q/j\), so the weight is at least \(m(D)\). It cannot exceed \(m(D)\), so \(|X_j|=q/j\), the pair is optimal, and \(Y\le A\). Hence \(h^j\in A\), so \(q\mid j\).
6. \(j\le 4\le q\) and \(q\mid j\) force \(q=j\). The case \(j=2\) would force \(q=2\), contradicting \(q\ge 4\). So \(q=j=4\).

Corollaries, all fully proved:
- **E2c is closed** (cyclic top, \(\mathrm{imageN}=2\)).
- **E2d-cyc is closed** (image 2, \(q\ge 8\), \(H/A\) cyclic).
- **E4c-cyc is closed** (image 4, \(q\ge 8\), \(H/A\) cyclic). E4c reduces to \(H/A\) noncyclic.
- E4b is consistent: \(\mathrm{imageN}=q=4\).

The same weight count at exponent 2, inside E4b, forces \(|X_2|=2\). If \(|X_2|=1\), then \((A\langle h^2\rangle,E)\) would have weight \(2m(D)\). The draft states \(|X_2|=2\) as known and does not write this sentence. It is a YES-side constraint, not a closure.

## 4. Proposition T2 — true after a two-line repair

**Claim.** If \(\mathrm{imageN}=2\), then \(D\not\le H\).

Steps 1–4 and 6–10 are correct under the standing assumption \(D\le H\).

- \(N_0=K\cap N=D\langle t^2\rangle\), and \(\mathrm{imageN}=2\) means \(HD=N_0\). Thus \(D\le H\) gives \(H=N_0\).
- \(u\in U\setminus R\) is central in \(M\), \([u,t]\in R\setminus\{1\}\), and \([u,t^2]=1\). So \(u\) centralizes \(N_0=H\), hence \(u\in C_P(H)=B\).
- An odd lift lies in \(tM\) or \(t^3M\). Since \(u\in Z(M)\) and \([u,t]\) has order 2, \([u,h_i]=[u,t]\ne 1\). The accepted action formula puts this commutator in \(\langle z_i\rangle\). The three lines of \(Z\) are distinct, so **at most one lift is odd**.
- Odd elements have order \(\ge 4\). Under \(D\le H\), \(H\le K\), so the odd coset \(h_3H\) has no involution.
- \(G_i\cong G_j\) by `overIso`, and \(H_i\) is characteristic, so \(\mathrm{inv}(H_i)\) is independent of \(i\). Subtract the common \(\mathrm{inv}(H)\). This does not need an isomorphism carrying \(H\) to \(H\), and it does not use H6. Line 3 contributes nothing, so no \(H_i\setminus H\) contains an involution.
- On an even line, \(H_i\le K\cap G_i\). Here \(|H|=|N_0|=2|D|\) and \(|P|=16|D|\), so \(|H_i|=|P|/4\). Also \(K\not\le G_i\) in Case 2, so \(|K\cap G_i|=|P|/4\). Thus \(H_i=K\cap G_i\).
- Lemma A puts every involution of \(G_i\) in \(K\cap G_i=H_i\), hence in \(H\le N\). So \(G_i\setminus N\) has no involution, contradicting F4. Lemma C is not required.

**The hole.** Step 5 says "\(y=h_1h_2h_3\) represents \(t\) modulo \(N_0\), so \(y\) is odd" and gives no reason. The printed representation is also slightly too strong: the odd coset of \(N_0\) in \(N\) is \(tN_0\cup t^3N_0\).

**Repair, using only accepted L3 §1.** Under \(D\le H\), \(H=N_0\). The same product satisfies \(y\in N\) and \([B,y]=Z\ne 1\), so \(y\notin C_P(B)=H=N_0\). Thus \(y\) is odd. Combined with "at most one odd lift", the image of \(y\) in \(P/M\) is odd if and only if exactly one lift is odd. The rest of the proof applies.

After this insertion, the image-2 sub-cell \(D\le H\) is closed. That is E2b-DH and E2d-DH. E2c and E2d-cyc are already closed by T1, with or without \(D\le H\).

## 5. Section 3 — the false sentence does not break the split

"Steps 3–5 do not use \(D\le H\)" is false for step 5. The only proof that \(y\) is odd uses \(H=N_0\).

The repair that \(u\in B\) in every image-2 cell is correct and does not use \(D\le H\): \(H\le HD=N_0\), and \(u\) centralizes \(N_0\), so \(u\in C_P(H)=B\). Step 4 then gives at most one odd lift in every image-2 cell.

Case I (exactly one odd line) and Case II (no odd lift) are therefore exhaustive. Nothing in the split needs the false sentence, and nothing in the split proves that either case occurs.

Checked constraints, all correct once \(u\in B\) is taken from the repair above:
- In Case I the odd coset of \(H\) has no involution, so no \(H_i\setminus H\) does.
- On an even line the exterior involutions lie in \((K\cap G_i)\setminus(N\cup H_i)=h_iHD\setminus h_iH\).
- An exterior involution \(g\notin H_i\) has \([B:C_B(g)]\ge 4\). Index 1 would give weight \(2m\); index 2 would make \((H\langle g\rangle,C_B(g))\) optimal and force \(g\in H_i\). The draft's "otherwise weight \(\ge m\), hence optimal" is loose for index 1, but the bound is right.
- \(\lambda_3(u)=1\) and \(\lambda_1(u)=\lambda_2(u)=0\), because an even lift is in \(M\) or \(t^2M\) and both centralize \(u\).
- In Case II the L3 normalization puts \(h_i\in(M\cap G_i)\setminus D\). The product of the renormalized lifts still acts on \(B\) by the sum of the three operators, so \(y\in D\setminus L_N\) and \([B,y]=Z\). Also \(u\in\bigcap B_i\).
- Each \(\lambda_i\) is \(P\)-invariant because \(B\) and \(B_i\) are normal and \(|B/B_i|=2\). The draft does not write this; it is immediate.
- \(H_MH\) is optimal in \(P\) of weight \(m\), with partner \(I\). In image 2, \(H_MH\le K\) and \(H_MHD=K\).

## 6. Open-cell constraints stated without proof

These are true. They are not closures, and the draft does not derive them.

- **E2b, \(C_E(x)=B\).** Here \([L_N:A]=2\), so \(L_N=A\langle x\rangle\). Since \(x\in H\) and \(B=Z(H)\le E\), one has \(B\le C_E(x)\) and \([E:B]=4\). The pair \((L_N,C_E(x))\) commutes in \(D\) and has weight \(2|A||E|/[E:C_E(x)]\). Index 1 gives weight \(2m\); index 2 gives an optimal pair, hence \(L_N\le A\). Both are impossible, so \(C_E(x)=B\).
- **Image 4 forces \(D\not\le H\), without T2.** L3 §1 gives \(H<N\). If \(\mathrm{imageN}=4\) and \(D\le H\), then \(H=N\). Thus in E4b and E4c one has \(L_N<D\). With L4b Lemma 2, E4b has \(L_N=A\), so \([D:A]\ge 2\). The draft's "\(\ge q/2=2\)" is the right number, but \(q/2\) is not derived there. The same count gives \([D:A]\ge q/2\) in every image-4 cell, hence \(\ge 4\) in E4c.
- E4b remains open. Proposition 3 uses \(E=A\) at \(H'=[E,h]\) and \(H_M'=Z\), and neither step survives for nonabelian \(A\).

## 7. Exhaustiveness of §5

Adopt the table only with the T2 repair. Then:
- \(\mathrm{imageN}\in\{2,4\}\) and \(q\ge 4\) a 2-power.
- At \(q=4\), \(H/A\) is \(C_4\) or \(C_2^2\). Image 4 and \(q=4\) force the cyclic case (L4b Lemma 2), so there is no missing elementary image-4 cell.
- E4a and E2a stay closed by the accepted L4b review. This draft does not redo them.
- E2c, E2d-cyc and E4c-cyc are closed by T1.
- Image 2 and \(D\le H\) is closed by repaired T2. If E2b had \([D:A]=2\), then \(D=L_N\le H\), so that row is inside the repaired closure. The surviving E2b rows have \([D:A]\ge 4\).
- Cases I and II partition the remaining image-2 rows.

No overlap and no missing residual.

## 8. Transfer — do not encode

The conditional sentences in §6 are hedged and must stay hedged. T1 needs equal weight, in particular \(C_P(H)=B\) and \(B\le E\). It does not transfer to `leaf_O6_plane_s1_strict` until that partner identity is checked. The line leaves do not inherit the conclusion \(q=4\) unless their own hypotheses match the ones listed in §6. T2's "at most one odd lift" uses image 2, \(H\le N_0\), and the §1 action formula; the contradiction \(D\le H\) also uses \(C_P(H)=B\) and F4.

## 9. Disposition

**Closed, adopt as written:** E2c; E2d-cyc; E4c-cyc.

**Closed only after the §4 repair:** every image-2 cell with \(D\le H\) (E2b-DH and E2d-DH).

**Open:** E4b; E4c-nc; E2b-I and E2b-II (\(q=4\), \(H/A\cong C_2^2\), \([D:A]\ge 4\), \(D\not\le H\)); E2d-I and E2d-II (\(q\ge 8\), \(H/A\) noncyclic, \(D\not\le H\)).

The leaf is not closed. Do not replace the skeleton `sorry`.
