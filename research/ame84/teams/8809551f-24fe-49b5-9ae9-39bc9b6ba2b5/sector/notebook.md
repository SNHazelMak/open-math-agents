# Sector trial, session 1

Plan: generate independent starts from the reference flat Cayley chart. Sample isotropic Gaussian Hermitian coordinates projected orthogonally off its 15 gauge rows in the trace metric; stratify squared radii over eight equal log intervals between 3840/17 and 65,280. Optimize on the entire normalized character space, allowing the initially flat bipartition to relax: three smooth-max L-BFGS passes, then proximal linearized minimax steps with simplex dual and true-max backtracking. Every fourth start gets a longer budget. Release new global incumbents into the unrestricted sphere. Do not mix released states into sector endpoint counts.

Replay from `research\ame84` with the supplied Python and four BLAS threads:

```
python -B teams\8809551f-24fe-49b5-9ae9-39bc9b6ba2b5\sector\search.py --seed 880955
```

- Verified (re-scored): with `--smoke` appended, the first chart point (squared radius 265.39088867645063) scores 1.2632242021305278 on the 35-cut engine. The reconstructed tensor passes the literal physical twisted-character check at residual below 1e-12. Its 13-orbit squared-loss maximum agrees with the squared engine score; the smooth-gradient directional check differs by less than 4e-10.
- Numerical: the same smoke test, deliberately limited to three smooth iterations and one minimax step, ended at engine score 0.8901565388411384. This is not a converged endpoint and is excluded from the histogram.
- Conjecture: neither L3 nor the proposed floor is settled by endpoint frequencies. `histogram.json` counts completed restarts within 1e-8 of the floor separately; other values are binned to four decimals and are not certified local floors. Unrounded scores, budgets and stopping statuses are retained. The final interrupted restart is excluded; `progress.jsonl` preserves phase scores. All reported state errors use `Problem(8,4).metrics`.

- Numerical, re-scored sector endpoint 0: 0.735766380959339 (budget); shell radius squared 265.3908887. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 1: 0.736190783776628 (budget); shell radius squared 2738.685901. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 2: 0.737189712004611 (budget); shell radius squared 29955.35965. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 3: 0.730349974027113 (budget); shell radius squared 517.2004296. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 4: 0.736067852866035 (budget); shell radius squared 5599.830211. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 5: 0.736618541321748 (budget); shell radius squared 39881.18571. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 6: 0.736360422410394 (budget); shell radius squared 1639.560632. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 7: 0.730378372689996 (budget); shell radius squared 11756.40056. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 8: 0.736401104344465 (budget); shell radius squared 251.6972792. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 9: 0.736191471966875 (budget); shell radius squared 2360.738086. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 10: 0.736685362601581 (budget); shell radius squared 23775.79505. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 11: 0.730094859090221 (budget); shell radius squared 589.4595053. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 12: 0.735857689512592 (budget); shell radius squared 5146.087539. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 13: 0.737625370338944 (budget); shell radius squared 33335.29471. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 14: 0.735459436317468 (budget); shell radius squared 1860.514133. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 15: 0.730222678378733 (budget); shell radius squared 10340.4077. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 16: 0.735357305174141 (budget); shell radius squared 278.2259537. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 17: 0.736082822463978 (budget); shell radius squared 2887.765777. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 18: 0.736386531849165 (budget); shell radius squared 17071.09037. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 19: 0.730154060577713 (budget); shell radius squared 665.6163743. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 20: 0.735710199476681 (budget); shell radius squared 5048.545477. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 21: 0.737251598077594 (budget); shell radius squared 61279.76691. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 22: 0.736320311944738 (budget); shell radius squared 1741.140907. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 23: 0.730253351858835 (budget); shell radius squared 15439.71168. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 24: 0.736393797279618 (budget); shell radius squared 231.6343107. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 25: 0.73583225743061 (budget); shell radius squared 2406.40756. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 26: 0.736129296098592 (budget); shell radius squared 30226.5901. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 27: 0.729947727655198 (budget); shell radius squared 858.9101379. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 28: 0.735899579468841 (budget); shell radius squared 7006.916576. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 29: 0.736726030780253 (budget); shell radius squared 34014.61404. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 30: 0.735336562882674 (budget); shell radius squared 1751.959923. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 31: 0.730137934646364 (budget); shell radius squared 7846.034179. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 32: 0.735063245847996 (budget); shell radius squared 326.5501165. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 33: 0.735900442623041 (budget); shell radius squared 3203.897552. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 34: 0.736857022916011 (budget); shell radius squared 27205.05522. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 35: 0.730225494030907 (budget); shell radius squared 596.0200279. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 36: 0.736250820932104 (budget); shell radius squared 4144.372344. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 37: 0.736526062618217 (budget); shell radius squared 53179.36607. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 38: 0.735821227076317 (budget); shell radius squared 1890.397866. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 39: 0.730377995321811 (budget); shell radius squared 15215.34708. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 40: 0.736488248448254 (budget); shell radius squared 235.5441036. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 41: 0.7366446316714 (budget); shell radius squared 2534.648988. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 42: 0.735815265480173 (budget); shell radius squared 17834.09963. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 43: 0.730317134792392 (budget); shell radius squared 626.1576065. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 44: 0.737247100269212 (budget); shell radius squared 6635.815782. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 45: 0.737509221999801 (budget); shell radius squared 41402.06562. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 46: 0.736104218952609 (budget); shell radius squared 1884.878315. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 47: 0.730233626559355 (budget); shell radius squared 10986.70581. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 48: 0.73628398883197 (budget); shell radius squared 241.1325821. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 49: 0.736106882704796 (budget); shell radius squared 2465.669316. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 50: 0.736560791558582 (budget); shell radius squared 18549.17578. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 51: 0.729931809274576 (budget); shell radius squared 797.0530884. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 52: 0.735941358521526 (budget); shell radius squared 4604.569231. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 53: 0.736897893743383 (budget); shell radius squared 49230.74333. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 54: 0.735042802854783 (budget); shell radius squared 1111.413491. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 55: 0.730128089450343 (budget); shell radius squared 12101.14687. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 56: 0.735324936164862 (budget); shell radius squared 451.543059. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 57: 0.736308079072183 (budget); shell radius squared 2846.920921. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 58: 0.73611713491482 (budget); shell radius squared 22683.06102. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 59: 0.730013530998631 (budget); shell radius squared 512.5202472. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 60: 0.736405576300914 (budget); shell radius squared 6064.777155. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 61: 0.737309741898343 (budget); shell radius squared 38138.54798. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 62: 0.735632649464342 (budget); shell radius squared 1779.481909. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 63: 0.730390897293244 (budget); shell radius squared 9761.254197. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 64: 0.735831735223454 (budget); shell radius squared 235.6077415. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 65: 0.736317481766101 (budget); shell radius squared 3804.367504. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 66: 0.736836354220611 (budget); shell radius squared 19897.49159. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 67: 0.730359236254562 (budget); shell radius squared 693.32239. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 68: 0.736230700269872 (budget); shell radius squared 6256.654827. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 69: 0.736123044800176 (budget); shell radius squared 34003.90188. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 70: 0.736521158156604 (budget); shell radius squared 1386.407214. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 71: 0.730208607485457 (budget); shell radius squared 12070.95781. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 72: 0.735670232177251 (budget); shell radius squared 295.3666676. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 73: 0.736156887118127 (budget); shell radius squared 3548.132278. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 74: 0.736153465068217 (budget); shell radius squared 28352.55929. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 75: 0.730216408520803 (budget); shell radius squared 560.0083227. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 76: 0.736351394526643 (budget); shell radius squared 4901.552114. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 77: 0.736168436345288 (budget); shell radius squared 39171.20979. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 78: 0.735555139836414 (budget); shell radius squared 1167.061749. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 79: 0.730341830750245 (budget); shell radius squared 11856.02319. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 80: 0.736073938917711 (budget); shell radius squared 301.1606541. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 81: 0.736769204208912 (budget); shell radius squared 2930.256977. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 82: 0.736803547535759 (budget); shell radius squared 16796.61361. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 83: 0.730114924802454 (budget); shell radius squared 677.1751064. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 84: 0.736584261173661 (budget); shell radius squared 4160.761438. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 85: 0.736403929442292 (budget); shell radius squared 33927.51401. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 86: 0.736414101496755 (budget); shell radius squared 1396.317694. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 87: 0.730360829352898 (budget); shell radius squared 15348.47871. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 88: 0.735887754566877 (budget); shell radius squared 266.3651936. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 89: 0.735893793306566 (budget); shell radius squared 3301.645988. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 90: 0.736635051882445 (budget); shell radius squared 32044.45382. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 91: 0.730289053265348 (budget); shell radius squared 862.2605258. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 92: 0.73627193882994 (budget); shell radius squared 4193.914412. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 93: 0.737268386875861 (budget); shell radius squared 45389.68837. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 94: 0.735750589759619 (budget); shell radius squared 950.4441142. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 95: 0.729969591201626 (budget); shell radius squared 15309.22246. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 96: 0.73549606829016 (budget); shell radius squared 384.6399873. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 97: 0.735811249994058 (budget); shell radius squared 2575.037071. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 98: 0.736381721302713 (budget); shell radius squared 21081.23763. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 99: 0.730163028331653 (budget); shell radius squared 923.909917. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 100: 0.737008536339719 (budget); shell radius squared 7341.857667. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 101: 0.736531834144756 (budget); shell radius squared 57906.27593. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 102: 0.735484329047992 (budget); shell radius squared 1643.846394. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 103: 0.729913767189202 (budget); shell radius squared 10930.62326. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 104: 0.735866647746009 (budget); shell radius squared 305.1169159. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 105: 0.735946301587423 (budget); shell radius squared 3223.52856. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 106: 0.736886183615381 (budget); shell radius squared 21769.8316. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 107: 0.730011956305157 (budget); shell radius squared 834.0566345. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 108: 0.735916277946012 (budget); shell radius squared 4817.949272. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 109: 0.736966334786591 (budget); shell radius squared 32745.82207. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 110: 0.735847489009147 (budget); shell radius squared 1622.482777. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 111: 0.730059924647843 (budget); shell radius squared 11117.51222. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 112: 0.735574907255283 (budget); shell radius squared 412.2064738. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 113: 0.736206733065113 (budget); shell radius squared 2286.636804. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 114: 0.736124821509503 (budget); shell radius squared 30205.92262. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 115: 0.730064790270819 (budget); shell radius squared 526.6965082. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 116: 0.736354665482226 (budget); shell radius squared 5084.932031. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 117: 0.736573130607188 (budget); shell radius squared 35941.81254. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 118: 0.735627488919933 (budget); shell radius squared 1615.264492. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 119: 0.72985990865492 (budget); shell radius squared 13869.98065. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 120: 0.736350443539466 (budget); shell radius squared 368.3780296. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 121: 0.735934075389585 (budget); shell radius squared 3298.661212. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 122: 0.736751465742369 (budget); shell radius squared 18161.95099. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 123: 0.730350590849318 (budget); shell radius squared 645.2394054. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 0: 0.735766380959339 (budget); shell radius squared 265.3908887. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 1: 0.736190783776628 (budget); shell radius squared 2738.685901. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 2: 0.737189712004611 (budget); shell radius squared 29955.35965. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 3: 0.730349974027113 (budget); shell radius squared 517.2004296. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 4: 0.736067852866035 (budget); shell radius squared 5599.830211. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 5: 0.736618541321748 (budget); shell radius squared 39881.18571. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 6: 0.736360422410394 (budget); shell radius squared 1639.560632. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 7: 0.730378372689996 (budget); shell radius squared 11756.40056. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 8: 0.736401104344465 (budget); shell radius squared 251.6972792. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 9: 0.736191471966875 (budget); shell radius squared 2360.738086. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 10: 0.736685362601581 (budget); shell radius squared 23775.79505. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 11: 0.730094859090221 (budget); shell radius squared 589.4595053. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 12: 0.735857689512592 (budget); shell radius squared 5146.087539. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 13: 0.737625370338944 (budget); shell radius squared 33335.29471. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 14: 0.735459436317468 (budget); shell radius squared 1860.514133. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 15: 0.730222678378733 (budget); shell radius squared 10340.4077. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 16: 0.735357305174141 (budget); shell radius squared 278.2259537. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 17: 0.736082822463978 (budget); shell radius squared 2887.765777. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 18: 0.736386531849165 (budget); shell radius squared 17071.09037. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 19: 0.730154060577713 (budget); shell radius squared 665.6163743. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 20: 0.735710199476681 (budget); shell radius squared 5048.545477. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 21: 0.737251598077594 (budget); shell radius squared 61279.76691. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 22: 0.736320311944738 (budget); shell radius squared 1741.140907. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 23: 0.730253351858835 (budget); shell radius squared 15439.71168. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 24: 0.736393797279618 (budget); shell radius squared 231.6343107. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 25: 0.73583225743061 (budget); shell radius squared 2406.40756. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 26: 0.736129296098592 (budget); shell radius squared 30226.5901. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 27: 0.729947727655198 (budget); shell radius squared 858.9101379. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 28: 0.735899579468841 (budget); shell radius squared 7006.916576. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 29: 0.736726030780253 (budget); shell radius squared 34014.61404. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 30: 0.735336562882674 (budget); shell radius squared 1751.959923. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 31: 0.730137934646364 (budget); shell radius squared 7846.034179. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 32: 0.735063245847996 (budget); shell radius squared 326.5501165. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 33: 0.735900442623041 (budget); shell radius squared 3203.897552. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 34: 0.736857022916011 (budget); shell radius squared 27205.05522. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 35: 0.730225494030907 (budget); shell radius squared 596.0200279. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 36: 0.736250820932104 (budget); shell radius squared 4144.372344. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 37: 0.736526062618217 (budget); shell radius squared 53179.36607. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 38: 0.735821227076317 (budget); shell radius squared 1890.397866. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 39: 0.730377995321811 (budget); shell radius squared 15215.34708. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 40: 0.736488248448254 (budget); shell radius squared 235.5441036. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 41: 0.7366446316714 (budget); shell radius squared 2534.648988. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 42: 0.735815265480173 (budget); shell radius squared 17834.09963. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 43: 0.730317134792392 (budget); shell radius squared 626.1576065. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 44: 0.737247100269212 (budget); shell radius squared 6635.815782. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 45: 0.737509221999801 (budget); shell radius squared 41402.06562. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 46: 0.736104218952609 (budget); shell radius squared 1884.878315. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 47: 0.730233626559355 (budget); shell radius squared 10986.70581. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 48: 0.73628398883197 (budget); shell radius squared 241.1325821. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 49: 0.736106882704796 (budget); shell radius squared 2465.669316. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 50: 0.736560791558582 (budget); shell radius squared 18549.17578. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 51: 0.729931809274576 (budget); shell radius squared 797.0530884. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 52: 0.735941358521526 (budget); shell radius squared 4604.569231. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 53: 0.736897893743383 (budget); shell radius squared 49230.74333. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 54: 0.735042802854783 (budget); shell radius squared 1111.413491. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 55: 0.730128089450343 (budget); shell radius squared 12101.14687. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 56: 0.735324936164862 (budget); shell radius squared 451.543059. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 57: 0.736308079072183 (budget); shell radius squared 2846.920921. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 58: 0.73611713491482 (budget); shell radius squared 22683.06102. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 59: 0.730013530998631 (budget); shell radius squared 512.5202472. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 60: 0.736405576300914 (budget); shell radius squared 6064.777155. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 61: 0.737309741898343 (budget); shell radius squared 38138.54798. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 62: 0.735632649464342 (budget); shell radius squared 1779.481909. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 63: 0.730390897293244 (budget); shell radius squared 9761.254197. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 64: 0.735831735223454 (budget); shell radius squared 235.6077415. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 65: 0.736317481766101 (budget); shell radius squared 3804.367504. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 66: 0.736836354220611 (budget); shell radius squared 19897.49159. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 67: 0.730359236254562 (budget); shell radius squared 693.32239. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 68: 0.736230700269872 (budget); shell radius squared 6256.654827. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 69: 0.736123044800176 (budget); shell radius squared 34003.90188. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 70: 0.736521158156604 (budget); shell radius squared 1386.407214. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 71: 0.730208607485457 (budget); shell radius squared 12070.95781. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 72: 0.735670232177251 (budget); shell radius squared 295.3666676. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 73: 0.736156887118127 (budget); shell radius squared 3548.132278. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 74: 0.736153465068217 (budget); shell radius squared 28352.55929. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 75: 0.730216408520803 (budget); shell radius squared 560.0083227. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 76: 0.736351394526643 (budget); shell radius squared 4901.552114. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 77: 0.736168436345288 (budget); shell radius squared 39171.20979. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 78: 0.735555139836414 (budget); shell radius squared 1167.061749. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 79: 0.730341830750245 (budget); shell radius squared 11856.02319. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 80: 0.736073938917711 (budget); shell radius squared 301.1606541. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 81: 0.736769204208912 (budget); shell radius squared 2930.256977. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 82: 0.736803547535759 (budget); shell radius squared 16796.61361. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 83: 0.730114924802454 (budget); shell radius squared 677.1751064. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 84: 0.736584261173661 (budget); shell radius squared 4160.761438. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 85: 0.736403929442292 (budget); shell radius squared 33927.51401. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 86: 0.736414101496755 (budget); shell radius squared 1396.317694. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 87: 0.730360829352898 (budget); shell radius squared 15348.47871. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 88: 0.735887754566877 (budget); shell radius squared 266.3651936. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 89: 0.735893793306566 (budget); shell radius squared 3301.645988. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 90: 0.736635051882445 (budget); shell radius squared 32044.45382. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 91: 0.730289053265348 (budget); shell radius squared 862.2605258. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 92: 0.73627193882994 (budget); shell radius squared 4193.914412. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 93: 0.737268386875861 (budget); shell radius squared 45389.68837. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 94: 0.735750589759619 (budget); shell radius squared 950.4441142. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 95: 0.729969591201626 (budget); shell radius squared 15309.22246. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 96: 0.73549606829016 (budget); shell radius squared 384.6399873. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 97: 0.735811249994058 (budget); shell radius squared 2575.037071. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 98: 0.736381721302713 (budget); shell radius squared 21081.23763. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 99: 0.730163028331653 (budget); shell radius squared 923.909917. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 100: 0.737008536339719 (budget); shell radius squared 7341.857667. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 101: 0.736531834144756 (budget); shell radius squared 57906.27593. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 102: 0.735484329047992 (budget); shell radius squared 1643.846394. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 103: 0.729913767189202 (budget); shell radius squared 10930.62326. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 104: 0.735866647746009 (budget); shell radius squared 305.1169159. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 105: 0.735946301587423 (budget); shell radius squared 3223.52856. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 106: 0.736886183615381 (budget); shell radius squared 21769.8316. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 107: 0.730011956305157 (budget); shell radius squared 834.0566345. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 108: 0.735916277946012 (budget); shell radius squared 4817.949272. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 109: 0.736966334786591 (budget); shell radius squared 32745.82207. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 110: 0.735847489009147 (budget); shell radius squared 1622.482777. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 111: 0.730059924647843 (budget); shell radius squared 11117.51222. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 112: 0.735574907255283 (budget); shell radius squared 412.2064738. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 113: 0.736206733065113 (budget); shell radius squared 2286.636804. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 114: 0.736124821509503 (budget); shell radius squared 30205.92262. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 115: 0.730064790270819 (budget); shell radius squared 526.6965082. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 116: 0.736354665482226 (budget); shell radius squared 5084.932031. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 117: 0.736573130607188 (budget); shell radius squared 35941.81254. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 118: 0.735627488919933 (budget); shell radius squared 1615.264492. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 119: 0.72985990865492 (budget); shell radius squared 13869.98065. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 120: 0.736350443539466 (budget); shell radius squared 368.3780296. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 121: 0.735934075389585 (budget); shell radius squared 3298.661212. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 122: 0.736751465742369 (budget); shell radius squared 18161.95099. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 123: 0.730350590849318 (budget); shell radius squared 645.2394054. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 124: 0.73627180437025 (budget); shell radius squared 4546.60075. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 125: 0.736296443219125 (budget); shell radius squared 41483.22162. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 126: 0.735733376126979 (budget); shell radius squared 1882.124012. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 127: 0.729945425389813 (budget); shell radius squared 9899.278687. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 128: 0.735974932323677 (budget); shell radius squared 268.5404695. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 129: 0.736284906128335 (budget); shell radius squared 3371.562718. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 130: 0.736105146787896 (budget); shell radius squared 16383.93138. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 131: 0.730508820289867 (budget); shell radius squared 603.8223406. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 132: 0.735594562052599 (budget); shell radius squared 7160.03093. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 133: 0.736614386279685 (budget); shell radius squared 33985.8521. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 134: 0.735565914197385 (budget); shell radius squared 1210.02757. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 135: 0.729932805060393 (budget); shell radius squared 11357.9831. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 136: 0.736401410513499 (budget); shell radius squared 254.3006712. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 137: 0.736093980212992 (budget); shell radius squared 2319.842418. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 138: 0.736205146723938 (budget); shell radius squared 19331.42692. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 139: 0.729901659316309 (budget); shell radius squared 585.0037907. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 140: 0.736317028830204 (budget); shell radius squared 4049.645591. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 141: 0.736405078722798 (budget); shell radius squared 32370.83127. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 142: 0.735645817690647 (budget); shell radius squared 1354.237043. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 143: 0.730210825290502 (budget); shell radius squared 8847.972107. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 144: 0.736244214718513 (budget); shell radius squared 235.1663425. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 145: 0.736299695373362 (budget); shell radius squared 3667.140931. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 146: 0.736604116777851 (budget); shell radius squared 23087.3405. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 147: 0.729963884852981 (budget); shell radius squared 555.7508883. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 148: 0.736618134902642 (budget); shell radius squared 7494.038232. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 149: 0.736836995253449 (budget); shell radius squared 32758.32554. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 150: 0.736100397318455 (budget); shell radius squared 1567.784266. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 151: 0.730084531781663 (budget); shell radius squared 12625.69587. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 152: 0.735848736822833 (budget); shell radius squared 303.739428. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 153: 0.736138824821089 (budget); shell radius squared 2194.607413. Replay the job command above, seed 880955.

- Numerical, re-scored sector endpoint 154: 0.736732156265944 (budget); shell radius squared 27348.51423. Replay the job command above, seed 880955.
