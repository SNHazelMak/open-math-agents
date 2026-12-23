# r06 / test3 — adversarial referee

**Overall: accept.** C9 excludes every length-four nonunit tail. With the NB6–8 unit exclusion this makes least onset \(N=5\) impossible. The argument is informal, not Lean-checked, and does not prove the all-index ceiling or any longer preperiod. No new claim is wrong, and none of C1–C10 is already in NB1–NB18.

## Mechanical screen

From `rounds\r06\test3` the author scripts were re-run with `python -B`. None was imported by the independent checker.

* `scan.py dense 5000000 4` reproduced the table: 4,951,417 starts, 14,854,251 steps, 11,406,285 above \(Q_1\), and exactly 33 events, all \((i,\operatorname{den},\mathrm{above})=(3,1,\mathrm{false})\). The first is \(k=23540\), \(Q_3=535\). Minimum denominator above the threshold at indices 2–4 is 3, at \(k=7\).
* `scan.py dense 2000 55`: 1,614 starts, 87,156 steps, 85,941 above, no denominator \(\le 2\). Minimum above the threshold is 3.
* `scan.py fields 15000 16`: 177,252 starts, 2,658,780 steps, 2,534,903 above, no denominator \(\le 2\). Minimum is 3.
* `compare.py 200`: 59,583 candidates, 503 prefixes through \(r_*\), no integral word. Matches the report.
* `all_lengths.py 150`: 8,934 values, maximum 506,250,000, 3,506 with \(c\nmid jq\), 46,597,232 pairs, no tail assertion.
* C4's certificate returns only \((m,l,p,n,b,G)=(1,11,147,415,12,13/80)\).

`referee\check.py` uses the conjugate form \((p+q\sqrt k)/r\) and does not use the author's triple. Through all bad \(k\le 30000\) and indices 1–6 there is no denominator \(\le 2\) above \(Q_1\); the minimum above the threshold is 3. Separately, for every bad \(k\le 50000\), \(Q_2>Q_1\) if and only if \(e>0\), and no such \(Q_2\) has denominator \(\le 2\). The rational example \(k=845/272\) has digits \((1,1,3,14,78)\), \(\tau_4=1008/13\), \(\nu_4=12544/169\), \(Q_4=81>1088/573\), and \(T_0=829/3\), so \(h=3\) and \(q=h^4\). The identity \(A_*=T_1+g_*(T_0-T_1)/q\) holds on \((8,8,15,50;52)\), \((33,33,34,280;287)\) and \((1,1,1,12;18)\).

## Proof audit

* **C1 — accept.** \(Q_2=2(sb+e)^2/(s[(s-2e)b-e])\) matches the trace recurrence. Badness gives \(s>1\) and \(\gcd(e,s)=1\), so \(s/\gcd(s,2)\) survives in the denominator. Under \(M_2>a\), \(0<e<s/2\), hence the only remaining case is \(s=4,e=1\) (\(s=2\) has no integer \(e\)). Then \(2b-1\mid 9\), so \(b\in\{1,2,5\}\) and \(v\in\{3,7,19\}\). Each prime divides \(a\), but \(v=8a^2/g\ge 4a>a\).
* **C2 — accept.** The product formula for \(\beta_i\) follows by induction from \(y_i=b_{i-1}U_{i-1}/U_i\), without using the unrefereed round-4 writeup. Conjugation fixes every \(T_j\). The Casoratian is \(q\), so \(hT_1\) is a rational root of a monic integral quadratic and the recurrence preserves \(hT_j\in\mathbb Z\). If \(h=1\) and \(E^\ell<Z<E^{\ell+1}\), then \(0<T_{\ell+1}<1\).
* **C3 — accept.** At index 3 the continuant gives \(T_0=2(b+1)(c+1)-1\), so \(h=1\) and \(Z=E^m\). The bound \(T_1<B_*+1/(2b+1)\) is strict, so \(T_1\le B_*\), killing \(m\ge 3\). For \(m=1\), the denominator divides \(2a^2\) and exceeds \(a^2\), hence equals \(2a^2\) because \(2a^2\) has no divisor strictly between \(a^2\) and \(2a^2\). Then \(b^2\mid(a^2-1)\) is impossible for \(2\le a\le b\); \(a=1\) is good. For \(m=2\), \(q\in\{2b,2b+1\}\), and both subcases are good or impossible.
* **C4 — accept.** The rational identities do not need integral \(q\). The three ranges of \(Z\) reduce to \(T_2=1\) (non-integral \(n\)), \(T_1=1/2\) (\(n-2\mid 9\) with \(n\ge 31\)), or \(m=4T_2\in\{1,2,3\}\) with \(l\le 233\). The certificate's divisibility constraints are necessary, and its only survivor forces \(20\mid a\le b=12\).
* **C5 — accept.** Non-powers give \(1\le w<h\) and \(d\mid(h^2-w^2)^2\), hence \(q\le h^4\). Equality is attained by the rational example in C11a, so the bound is sharp once integrality of \(k\) is dropped. At a genuine tail, \(h=1\) is exactly the unit branch.
* **C6 — accept.** The parenthetical on propagation is loose: one divisible term need not make both neighbors divisible. The displayed Casoratian still gives \(\gcd(h,hT_j)=1\), since a first divisible term forces a consecutive pair and then \(T_0\). The squarefree decomposition \(h^2=w^2+u_0ee'\), \(fw=e+e'\) follows from \(qd=(v-w)^2\). The length-four formula \(h=m/\gcd(m,2r_*s)\) was expanded from the continuant and matches. Thus \(q=p\) and \(q=2p\) contradict NB1.
* **C7 — accept** as an exact finite search, not a proof of the ceiling. Counts and the 33 sub-threshold events match an independent conjugate scan on a smaller box.
* **C8 — accept.** The pre-squarefree identity \(A_*=T_1+g_*(T_0-T_1)/q\) is the trace of \(Z=T_0+(T_0-A_*)(\alpha-q)/t\), which follows from \(r=(Ax_4+B)/(Cx_4+D)\) and \(1/x_4=(\alpha-q)/t\). The squarefree descent then forces \(e'=1\) and \(m=h\), and the three values of \(\ell\) contradict \(A_*=2(s+1)(m+1)-1\). C9 does not use this specialization.
* **C9 — accept.** This is the new result. Off the unit branches, \(h\ge 2\) and \(h\mid m\). Integrality of every \(F_j\) uses \(F_\ell=hA_*\) and \(R_j-R_{j-1}=V_j\); coprimality of the \(V_j\) spreads \(h\mid F_j\). Equations (1) and (2) are the linear system and the Casoratian of \(F_j=(tV_j+g_*V_{j+1})/q\). Case \(\ell=0\) gives \(0<X=h-B_*w\) and \(T_0-A_*<Jh\le(J-1)(m+1)\le T_0-A_*\). For \(\ell\ge 1\) and \(J>1\), monotonicity is the one compressed step: \(B_*\le g_*\) and \(J\ge 2\) give \(F_1/h>J\), so \(A_*>2(m+1)^2-1\ge A_*\). For \(J=1\), \(\ell=1\) and \(t=2U\) make \(zr_*\) differ from the integer \(2m(s+1)\) by a fraction in \((0,1)\). No external computation enters.
* **C10 — accept** as a finite inverse search. Both scripts reproduce the stated counts and find no word. It is redundant once C9 is granted.
* **C11a — accept.** The rational orbit is exactly as stated, including \(h=3\) and \(q=h^4\). It kills an integral-free proof and is not a counterexample for integer \(k\).
* **C11b — no_proof.** No argument in the report, and no search here, proves the ceiling for integral \(k\) at every index \(\ge 4\), or excludes preperiods longer than 5. The obstruction named at length five is real: the previous continuant ratio need not be an integer, so \(X\ge 1\) can fail.

## Scope

Upstream `four_to_two` already gives \(N\le 4\Rightarrow N\le 2\). The new unconditional statement is \(N\le 5\Rightarrow N\le 2\). The open board steps are unchanged beyond that shift: the strong ceiling at indices \(\ge 4\), and every preperiod \(N\ge 6\).
