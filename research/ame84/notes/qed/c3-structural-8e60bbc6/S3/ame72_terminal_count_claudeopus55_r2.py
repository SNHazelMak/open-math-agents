"""Count terminal (unsewable) diagrams in the AME(7,2) m=3 calculus and in its certificate. Exact."""
import json
C = json.load(open('toy_certificate_n7_d2_m3.json'))
D = {int(k): v for k, v in C['diagrams'].items()}
n = 7
def terminal(G):
    m = len(G[0])
    return all(sum(1 for s in range(n) if G[s][i] == j) < 4 for i in range(m) for j in range(m))
term = {k for k, G in D.items() if terminal(G)}
touched = set()
for it in C['relations_used']:
    touched |= {int(k) for k in it['relation']}
kinds = {'rank_with_terminal_term': 0}
for it in C['relations_used']:
    r = {int(k) for k in it['relation']}
    if all(('/' not in v) for v in it['relation'].values()) and (r & term):
        kinds['rank_with_terminal_term'] += 1
print(json.dumps({'diagram_orbits_m3': len(D), 'terminal_orbits_m3': len(term),
                  'orbits_touched_by_certificate': len(touched),
                  'terminal_orbits_touched_by_certificate': len(touched & term), **kinds}))
