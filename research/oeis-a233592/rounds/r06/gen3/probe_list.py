"""List integer trace-zero q words at small depth."""
ns = {}
src = open(r"research\oeis-a233592\rounds\r06\gen3\probe_parity.py", encoding="utf-8").read().split('print("good-case')[0]
exec(src, ns)
q_of = ns["q_of"]

def scan(depth, bound):
    found = []
    def rec(prefix):
        if len(prefix) == depth:
            r = q_of(prefix)
            if hasattr(r, "denominator") and r.denominator == 1 and r > prefix[0]:
                found.append((list(prefix), int(r)))
            return
        lo = prefix[-1] if prefix else bound
        for b in range(1, lo + 1):
            rec(prefix + [b])
    rec([])
    return found

for depth, bound in ((4, 12),):
    found = scan(depth, bound)
    print("depth", depth, "valid q>d0", len(found))
    for item in found[:12]:
        print(" ", item)
