"""Shorten the last component of our own (non-private, non-structure) declaration names in the assembled
submission (local tooling only). One compile with `lake env lean -i` gives every usage/definition range; each name
gets a fresh globally-unique short component (absent from the file as a token), so resolution is unchanged.
Re-verify with a full compile afterwards.
Usage: py -X utf8 tools\\shorten.py [--reuse]
"""
import json, os, re, subprocess, sys, collections, time, itertools

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dedup2

OUT, FC, HDR = dedup2.OUT, dedup2.FC, dedup2.HDR
DECL = re.compile(r"^((?:protected |noncomputable |@\[simp\] )*)(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)")


def main():
    sub_path, it_path = os.path.join(OUT, "mo-27861.lean"), os.path.join(OUT, "inline_test.lean")
    sub, it = open(sub_path, encoding="utf-8").read(), open(it_path, encoding="utf-8").read()
    body = sub[len(HDR):]
    assert it.endswith(body)
    pre = it[:len(it) - len(body)]
    body_start = pre.count("\n")
    lines = it.split("\n")
    ilean = os.path.join(OUT, "_short.ilean")
    test = os.path.join(OUT, "_short.lean")
    if "--reuse" not in sys.argv:
        open(test, "w", encoding="utf-8", newline="\n").write(it)
        if os.path.exists(ilean):
            os.remove(ilean)
        t0 = time.time()
        p = subprocess.run(["lake", "env", "lean", "-i", ilean, test], cwd=FC, capture_output=True, text=True,
                           encoding="utf-8")
        print(f"compile rc {p.returncode} in {time.time() - t0:.0f}s")
        if not os.path.exists(ilean):
            print((p.stdout + p.stderr)[-3000:])
            sys.exit(1)
    refs = {}
    for k, v in json.load(open(ilean, encoding="utf-8"))["references"].items():
        try:
            kk = json.loads(k)
        except Exception:
            continue
        if isinstance(kk, dict) and "c" in kk:
            refs[kk["c"]["n"]] = v
    # our declarations: name -> definition line
    decls, _ = dedup2.parse(lines)
    ours = {}
    for d in decls:
        hdr = next((l for l in d[3] if DECL.match(l)), None)
        m = hdr and DECL.match(hdr)
        if not m or d[0] < body_start:
            continue
        ours[dedup2.full(d[1], d[2])] = d
    tokens = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", it))
    alphabet = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
    gen = (("Q" + "".join(t)) for n in itertools.count(1) for t in itertools.product(alphabet, repeat=n))
    # children (aux constants other than compiler-generated proof_/match_/eq_) make renaming riskier: skip
    kids = collections.defaultdict(list)
    for cn in refs:
        if "." in cn:
            kids[cn.rsplit(".", 1)[0]].append(cn)
    plan = []
    for nm, d in ours.items():
        last = nm.split(".")[-1]
        if len(last) <= 3 or nm not in refs or nm.startswith("OMA."):
            continue
        if any(refs[c].get("usages") for c in kids.get(nm, [])):
            continue
        us = refs[nm].get("usages", [])
        plan.append((len(us) * (len(last) - 3) + len(last), nm, last))
    plan.sort(reverse=True)
    edits = collections.defaultdict(list)
    renamed, skipped = 0, 0
    for _, nm, last in plan:
        new = next(gen)
        while new in tokens:
            new = next(gen)
        r = refs[nm]
        sites = ([r["definition"]] if r.get("definition") else []) + r.get("usages", [])
        es = []
        ok = True
        for u in sites:
            l0, c0, l1, c1 = u[:4]
            if l0 >= len(lines):
                continue
            if l0 != l1:
                ok = False
                break
            w = lines[l0][c0:c1]
            # replace the component equal to `last` (last occurrence) inside the identifier text
            for mm in reversed(list(re.finditer(r"(?<![A-Za-z0-9_'])" + re.escape(last) + r"(?![A-Za-z0-9_'])", w))):
                es.append((l0, c0 + mm.start(), c0 + mm.end()))
                break
            else:
                ok = False
                break
        if not ok:
            skipped += 1
            continue
        renamed += 1
        tokens.add(new)
        for l0, a, b in es:
            edits[l0].append((a, b, new))
    for l0, es in edits.items():
        s = lines[l0]
        es = sorted(set(es), reverse=True)
        for (a, b, new), nxt in zip(es, es[1:] + [None]):
            if nxt is not None:
                assert nxt[1] <= a, (l0, es)
            s = s[:a] + new + s[b:]
        lines[l0] = s
    nit = "\n".join(lines)
    assert nit.startswith(pre)
    nb = nit[len(pre):]
    open(it_path, "w", encoding="utf-8", newline="\n").write(nit)
    open(sub_path, "w", encoding="utf-8", newline="\n").write(HDR + nb)
    print(f"renamed {renamed}, skipped {skipped}; size {len((HDR + nb).encode()) // 1024} KiB")


if __name__ == "__main__":
    main()
