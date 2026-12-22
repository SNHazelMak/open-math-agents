import subprocess, re, os, json, sys
S = r"C:\Users\hazelmak\.copilot\session-state\1d5cd6b1-1ce3-42d6-ae1f-c3985af12b38\files"
ids = set(l.split("\t")[0] for l in open(os.path.join(S, "nt_unsolved.tsv"), encoding="utf-8"))
def ls(path):
    out = subprocess.run(["git", "ls-tree", "--name-only", "upstream/main", path], capture_output=True, text=True, encoding="utf-8").stdout
    return [l.strip() for l in out.splitlines()]
reds = [r[len("reductions/"):-len(".lean")] for r in ls("reductions/")]
proofs = set(p[len("proofs/"):-len(".lean")] for p in ls("proofs/"))
def root(node):
    # node like mo-131973.R2.H1.R1 ; root id is prefix before first ".R<digit>"
    m = re.match(r"^(.*?)\.R\d+(\..*)?$", node)
    return m.group(1) if m else node
mine = [r for r in reds if root(r) in ids]
print("reduction files for NT unsolved:", len(mine))
# step ids: reduction node + .H<k>; we need defs, read file content (local worktree first, else upstream)
steps = []
for r in mine:
    local = os.path.join("reductions", r + ".lean")
    if os.path.exists(local):
        txt = open(local, encoding="utf-8").read()
    else:
        txt = subprocess.run(["git", "show", f"upstream/main:reductions/{r}.lean"], capture_output=True, text=True, encoding="utf-8").stdout
    for m in re.finditer(r"^def (H\d+)\s*:\s*Prop\s*:=\s*\n?(.*?)(?=\n(?:/--|def |theorem |private |lemma |end |noncomputable |abbrev |@\[|section|namespace|open |variable)|\Z)", txt, re.S | re.M):
        sid = f"{r}.{m.group(1)}"
        if sid in proofs:
            continue
        # skip if a deeper reduction of this step exists and has its own steps (step is "reduced"); keep anyway but flag
        reduced = any(x.startswith(sid + ".R") for x in reds)
        body = re.sub(r"\s+", " ", m.group(2)).strip()
        steps.append((sid, reduced, len(body), body))
print("open steps:", len(steps))
json.dump(steps, open(os.path.join(S, "nt_open_steps.json"), "w", encoding="utf-8"), ensure_ascii=False)
leaf = [s for s in steps if not s[1]]
print("leaf open steps:", len(leaf))
with open(os.path.join(S, "nt_open_steps.txt"), "w", encoding="utf-8") as o:
    for s in sorted(leaf, key=lambda x: x[2]):
        o.write(f"{s[0]} :: {s[3][:400]}\n")
