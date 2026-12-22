# Exhaustive Aut-graph on p-groups from the census, restricted to orders
# whose successor is still identified. Finds every cycle whose members all
# have order <= MAX and Aut a p-group.
import glob
import os
from collections import defaultdict

BASE = r"C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-shiny-goggles\research\mo-27861\search\out"


def is_ppow(n, p):
    if n < 1:
        return False
    while n % p == 0:
        n //= p
    return n == 1


def load(n):
    edges = {}
    files = [
        f
        for f in glob.glob(os.path.join(BASE, f"ag_{n}_*.txt"))
        if not f.endswith(".done")
    ]
    for f in files:
        with open(f, encoding="utf-8", errors="replace") as fh:
            for line in fh:
                parts = line.split()
                if len(parts) < 7:
                    continue
                nn, i, flag, s, idn, idi, z = parts[:7]
                edges[(int(nn), int(i))] = (flag, int(s), int(idn), int(idi), int(z))
    return edges


def analyze(p, max_order):
    orders = []
    e = p
    while e <= max_order:
        orders.append(e)
        e *= p
    graph = {}
    for n in orders:
        graph.update(load(n))
    print(f"=== p={p} orders={orders} nodes_loaded={len(graph)} ===")
    # successor: None means leaves the identified p-group region of order <= max_order
    succ = {}
    leave = defaultdict(int)
    stay = 0
    for (n, i), (flag, s, idn, idi, z) in graph.items():
        if flag == "cyc":
            succ[(n, i)] = ("cyclic",)
            leave["cyclic"] += 1
            continue
        if not is_ppow(s, p):
            succ[(n, i)] = ("not-p-group", s)
            leave["not-p-group"] += 1
            continue
        if s > max_order or flag != "ok" or idn == 0:
            succ[(n, i)] = ("unidentified-or-larger", s, flag)
            leave["unidentified-or-larger"] += 1
            continue
        succ[(n, i)] = ("edge", idn, idi)
        stay += 1
    print(f"identified p-group edges inside region: {stay}")
    print("leaves:", dict(leave))

    # cycles in the identified functional graph
    seen = set()
    cycles = []
    fixed = []
    for start in list(succ):
        if start in seen or succ[start][0] != "edge":
            continue
        path = []
        pos = {}
        cur = start
        while cur not in pos and cur not in seen and succ.get(cur, ("",))[0] == "edge":
            pos[cur] = len(path)
            path.append(cur)
            cur = (succ[cur][1], succ[cur][2])
        seen.update(path)
        if cur in pos:
            cyc = path[pos[cur] :]
            if len(cyc) == 1:
                fixed.append(cyc)
            else:
                cycles.append(cyc)
    print(f"fixed points: {fixed}")
    print(f"cycles length>=2: {cycles}")

    # among identified edges, record those with class-relevant balance |Aut| <= |G|
    shrink = []
    equal = []
    for (n, i), info in succ.items():
        if info[0] != "edge":
            continue
        s = graph[(n, i)][1]
        if s < n:
            shrink.append(((n, i), s, info[1], info[2]))
        elif s == n:
            equal.append(((n, i), info[1], info[2]))
    print(f"shrinking identified edges: {len(shrink)}")
    for row in shrink:
        print("  shrink", row)
    print(f"equal-order identified edges: {len(equal)}")
    for row in equal:
        print("  equal", row)
    return cycles, fixed


if __name__ == "__main__":
    analyze(2, 256)
    analyze(3, 243)
    analyze(5, 125)
    analyze(7, 343)
    # 729 is partial; still report identified edges and p-power Aut orders
    g = load(729)
    print(f"=== partial 729 nodes {len(g)} ===")
    pp = []
    for (n, i), (flag, s, idn, idi, z) in g.items():
        if flag != "cyc" and is_ppow(s, 3):
            pp.append((i, s, flag, idn, idi))
    pp.sort()
    print(f"729 with |Aut| a 3-power: {len(pp)}")
    from collections import Counter

    print(Counter(s for _, s, _, _, _ in pp))
    print("ids", [i for i, s, _, _, _ in pp])
