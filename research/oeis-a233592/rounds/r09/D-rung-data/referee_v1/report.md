# D-rung-data referee checkpoints

## C1 — PROVED, trivial_or_known

The source is `submit/oeis-a233592.R1.H1.R1.lean:38–62`, not the H2 file cited for indexing. The Lean lemmas quantify over integers, whereas the searches use rational $k$. Their algebra carries over: the positive entries and $s$ are nonzero, and substitution of $\delta t=2BD$ in the radicand equation gives $kCD(BC+\delta)=AB(AD+\delta)$. In odd parity $AD+\delta=BC$, hence $kD(BC+\delta)=AB^2$ after cancelling $C$. Multiply by $A$ and use $AD=BC-\delta$ to obtain $B^2(kC^2-A^2)=k\delta^2$. In even parity $BC+\delta=AD$, hence $kCD^2=B(AD+\delta)$ after cancelling $A$. Multiply by $C$ and use $BC=AD-\delta$ to get $D^2(A^2-kC^2)=\delta^2$. The last matrix step gives $s\mid B,D$; dividing by $s^2$ proves C1. There is no new norm lemma here.

## Script audit and checkpoints

`probe.py` computes $k$ by definition rather than asserting the radicand identity separately. Its `zero_lt_Z_lt_d2_count` is restricted to integral $Z$; `dist_extra.py` tests the rational band as advertised. Isolated reruns of `py -B -X utf8 probe.py 1 12 10` and `py -B -X utf8 dist_extra.py` reproduced both archived files byte-for-byte. C3 and C4 counts and C5 numerator hit counts agree so far. The full length-5 rerun is underway.

## C2–C4 — COMPUTED independently

`independent.py` completed successfully: 4,368 / 31,824 / 24,310 words at lengths 5 / 7 / 8. The five C2 rows and denominators, all C3–C4 extrema and counts, and both C5 numerator hit vectors reproduce. C2 uses $w_3$ instead of $w_2$ and “last two” instead of 720 and 180. C4's three examples are genuine; the first $Z=9$ word is $(5,5,8,8,9,9,9,9)$.

## C5 — DEAD END interpretation

The rational control nodes $(1,1,1,1,1)$ and $(1,1,1,1,1,1)$ already have fractional $Z=4/39,1/25$. No loss of integrality is demonstrated under the actual integer-$k$ premise. What changes is the prefix-dependent coefficient in the content cancellation.

## Final checkpoint

The full `py -B -X utf8 probe.py 12 4 4` rerun completed successfully and reproduced the archived JSON byte-for-byte. `independent.py` also passed with the full 28-element exception set and controls. The final report is `D-rung-data\referee_v1.md`.
