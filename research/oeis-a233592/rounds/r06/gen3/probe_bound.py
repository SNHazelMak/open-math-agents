"""Is trace-zero q always <= 2*d0, with equality only at depth 2?"""
ns = {}
src = open(r"research\oeis-a233592\rounds\r06\gen3\probe_parity.py", encoding="utf-8").read()
src = src.split('print("good-case')[0]
exec(src, ns)
q_of = ns["q_of"]

viol = []
eq_late = []
n_int = 0
def scan(depth, bound):
    global n_int
    def rec(prefix):
        global n_int
        if len(prefix) == depth:
            r = q_of(prefix)
            if hasattr(r, "denominator") and r.denominator == 1 and r > 0:
                n_int += 1
                d0 = prefix[0]
                if r > 2 * d0:
                    viol.append((prefix, int(r)))
                elif r == 2 * d0 and depth != 2:
                    eq_late.append((prefix, int(r)))
            return
        lo = prefix[-1] if prefix else bound
        for b in range(1, lo + 1):
            rec(prefix + [b])
    rec([])

for depth, bound in ((2, 6), (3, 8), (4, 5), (5, 4)):
    n_int = 0
    scan(depth, bound)
    print(f"depth {depth} bound {bound} int_q={n_int} viol={len(viol)} eq_late={len(eq_late)}")
print("viol ex", viol[:5])
print("eq_late ex", eq_late[:5])
