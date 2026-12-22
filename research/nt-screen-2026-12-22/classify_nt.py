import json, os, re, subprocess, csv, sys
S = r"C:\Users\hazelmak\.copilot\session-state\1d5cd6b1-1ce3-42d6-ae1f-c3985af12b38\files"
WT = os.getcwd()
pool = json.load(open(os.path.join(S, "nt_pool.json"), encoding="utf-8-sig"))
proofs = set(l.strip()[len("proofs/"):-len(".lean")] for l in subprocess.run(
    ["git", "ls-tree", "--name-only", "upstream/main", "proofs/"], capture_output=True, text=True, encoding="utf-8").stdout.splitlines())
bad = re.compile(r"Tendsto|atTop|Filter|∀ᶠ|∃ᶠ|Real\.|Complex|Infinite|density|Asymptotic|limsup|liminf|Measure|Irrational|Transcendental|ℝ|ℂ|deriv|tsum|Summable|HasSum|\.Finite|Polynomial|Set\.ncard|cardinal", re.I)
rows = []
for p in pool:
    pid = p["id"]
    if pid in proofs:
        continue
    f = os.path.join(WT, "statements", pid + ".lean")
    st = "(no local file)"
    if os.path.exists(f):
        txt = open(f, encoding="utf-8").read()
        m = re.search(r"theorem\s+\S+\s*(.*?):=\s*by", txt, re.S)
        st = re.sub(r"\s+", " ", m.group(1)).strip() if m else "(?)"
    rows.append((pid, p.get("difficulty"), p.get("title"), st))
print("unsolved", len(rows))
with open(os.path.join(S, "nt_unsolved.tsv"), "w", encoding="utf-8") as o:
    for r in rows:
        o.write("\t".join(str(x) for x in r) + "\n")
good = [r for r in rows if re.match(r"^:?\s*∀", r[3]) and not bad.search(r[3])]
print("forall-computational", len(good))
with open(os.path.join(S, "nt_forall.txt"), "w", encoding="utf-8") as o:
    for r in good:
        o.write(f"{r[0]} [{r[1]}] {r[2]} :: {r[3][:260]}\n")
