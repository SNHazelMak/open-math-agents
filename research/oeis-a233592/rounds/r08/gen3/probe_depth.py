"""Escape depth versus conductor data, non-integral candidates."""
from probe_sden import split_c, primes_of, v_p, run_candidate

def survey(qmax, steps=12):
    worst = []
    over = []
    n = 0
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        if c <= 1:
            continue
        odd = [p for p in primes_of(c) if p % 2]
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            r = run_candidate(q, j, steps=steps)
            if not r or r["escaped"] == "overflow" or r["hit"]:
                if r and r["hit"]:
                    print("HIT", q, j)
                continue
            if not isinstance(r["escaped"], int):
                # survived steps
                depth = steps + 1
            else:
                depth = r["escaped"]  # index where b > q, so steps until escape
            n += 1
            omega = len([p for p in odd if v_p(c, p) > v_p(j, p)])
            # lemma: depth <= 2*omega + 1 ? 
            if omega == 0:
                continue
            if depth > 2 * omega + 1 and len(over) < 8:
                over.append((q, j, c, depth, omega, r["obstruct"]))
            if len(worst) < 5 or depth > worst[-1][0]:
                worst.append((depth, q, j, c, omega))
                worst = sorted(worst, reverse=True)[:5]
    print("n", n, "worst", worst)
    print("depth > 2*omega+1", over[:6])

if __name__ == "__main__":
    survey(120, 10)
