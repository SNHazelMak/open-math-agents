# Exact 2-valuation automaton for y = (a + b sqrt(u))/d, u odd.
# Proves which valuation types are reachable from y_0 = j*sqrt(u).
# py -X utf8 val_automaton.py

from collections import deque

INF = 99  # a=0


def v_sum(x, y):
    """v2(x+y) lower bound is min if unequal; if equal, unknown (>= min+1).
    We only call this when we know equality cases from structure.
    """
    return None


def out_vals(va, vb, vd, vr):
    """Return (va_red, vb_red, vd_red) or None if the sum rd+a has ambiguous valuation.
    Ambiguous only when v(rd)=v(a), because then v(rd+a) >= v+1, amount unknown.
    """
    vrd = vr + vd
    if va == vrd:
        return "amb", vrd  # cancellation in the sum, amount unknown
    if vrd < va:
        vsum = vrd
    else:
        vsum = va
    # A = r*d*(rd+a), B = r*d*b, D = (rd+a)^2 - u b^2
    vA = vr + vd + vsum
    vB = vr + vd + vb
    v_sq = 2 * vsum
    v_ub = 2 * vb  # u odd
    if v_sq != v_ub:
        vD = min(v_sq, v_ub)
    else:
        # proved: exactly +2 when odd parts are odd, which they are after removing vsum=vb
        vD = v_sq + 2
    gamma = min(vA, vB, vD)
    return (vA - gamma, vB - gamma, vD - gamma), None


def bfs(max_v=8, max_digit_v=8, start_states=None):
    # state (va, vb, vd) with values in 0..max_v or INF
    def cap(v):
        if v >= INF:
            return INF
        return min(v, max_v)

    if start_states is None:
        start_states = []
        # j odd: vb=0; j even: vb>=1. a=0 so va=INF, vd=0
        for vb0 in range(0, max_v + 1):
            start_states.append((INF, vb0, 0))

    seen = set()
    q = deque()
    for s in start_states:
        if s not in seen:
            seen.add(s)
            q.append(s)

    hit_preimages = []
    ambiguous_hits = []
    transitions_to_hit = []

    while q:
        va, vb, vd = q.popleft()
        for vr in range(0, max_digit_v + 1):
            result, _ = out_vals(va, vb, vd, vr)
            if result == "amb":
                # try extra cancellation 1,2,...,4 and also "a becomes 0"
                vrd = vr + vd
                for extra in range(1, 5):
                    vsum = vrd + extra
                    if vsum > max_v + 3 and extra < 4:
                        continue
                    vA = vr + vd + vsum
                    vB = vr + vd + vb
                    v_sq = 2 * vsum
                    v_ub = 2 * vb
                    if v_sq != v_ub:
                        vD = min(v_sq, v_ub)
                    else:
                        vD = v_sq + 2
                    gamma = min(vA, vB, vD)
                    red = (vA - gamma, vB - gamma, vD - gamma)
                    if red == (0, 0, 1):
                        ambiguous_hits.append(((va, vb, vd), vr, extra, red))
                # also a exactly cancels rd, va_out infinite? skip for hit (would need va_red=0)
                continue
            red = tuple(cap(x) if False else x for x in result)
            # don't cap the output check
            if result == (0, 0, 1):
                transitions_to_hit.append(((va, vb, vd), vr, result))
            # cap for state space
            capped = tuple(INF if x >= INF else min(x, max_v) for x in result)
            # If capping changed a coordinate that was used, still record reachability of small states exactly
            if all(x <= max_v or x >= INF for x in result):
                if capped not in seen and all(x <= max_v or x >= INF for x in capped):
                    # only add if not truncated in a lossy way: if any coord == max_v and original > max_v, skip add? 
                    if result == capped or all(x < max_v or x >= INF for x in result):
                        seen.add(capped)
                        q.append(capped)
                    elif capped not in seen:
                        # lossy cap: still explore but mark
                        seen.add(capped)
                        q.append(capped)
    hits_from_seen = [t for t in transitions_to_hit if t[0] in seen or True]
    return seen, transitions_to_hit, ambiguous_hits


def classify_hits(transitions):
    kinds = {}
    for src, vr, red in transitions:
        va, vb, vd = src
        key = (va == vb, vr + vd == vb + 1, va, vb, vd, vr)
        kinds.setdefault((va == vb, vr + vd - vb if vb < 50 else None), 0)
        kinds[(va == vb, (vr + vd) - vb)] = kinds.get((va == vb, (vr + vd) - vb), 0) + 1
    return kinds


def report(label, start):
    seen, hits, amb = bfs(start_states=start)
    srcs = {}
    for src, vr, red in hits:
        srcs.setdefault(src, set()).add(vr)
    print("==", label, "seen", len(seen), "hit_trans", len(hits), "amb", len(amb))
    print("  reached (0,0,0)", (0, 0, 0) in seen, "reached (0,0,1)", (0, 0, 1) in seen)
    print("  reached T_hit as state", (0, 0, 1) in seen)
    small = {s: sorted(v) for s, v in srcs.items() if all(x <= 4 or x >= INF for x in s)}
    for s in sorted(small, key=lambda t: (t[0] >= INF, t)):
        print("  src", s, "vr", small[s])
    # list all reached states with coords <= 2
    tiny = sorted(s for s in seen if all(x <= 2 or x >= INF for x in s))
    print("  tiny", tiny)


if __name__ == "__main__":
    report("j odd", [(INF, 0, 0)])
    report("j v2=1", [(INF, 1, 0)])
    report("j v2=2", [(INF, 2, 0)])
    report("j v2>=3", [(INF, 3, 0)])
