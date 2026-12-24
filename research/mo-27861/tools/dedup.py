"""Remove exact-duplicate top-level declarations from the assembled submission (shared body of
lean/assembly/mo-27861.lean and inline_test.lean).

For each group of textually identical column-0 declaration blocks, the first is kept (namespace nsA). Later copies
(namespace nsB) are deleted, and an explicit `open nsA (n1 n2 ...)` is inserted at the deletion point and after every
later structural line (namespace/section/end) that leaves the scope at exactly nsB. Lean only consults open
declarations when no namespace-walk candidate exists, which is the case once nsB.n is gone.
Instances, local/scoped declarations and anonymous declarations are never deduplicated.
Usage: py -X utf8 tools\\dedup.py [--skip name1,name2] [--dry]
"""
import os, re, sys, collections

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "lean", "assembly")
HDR = "import OMAStatements.S_mo_27861\nimport Mathlib\n\n"
DECL = re.compile(r"^(?:private |protected |noncomputable |@\[simp\] )*(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)")


def parse(lines):
    stack, items, cur = [], [], None
    for i, l in enumerate(lines):
        if re.match(r"\S", l):
            cur = None
            m = re.match(r"(namespace|section)\b\s*(\S*)", l)
            if m:
                stack.append((m.group(1), m.group(2)))
                items.append(("S", i, ns_of(stack)))
                continue
            if re.match(r"end\b", l):
                stack.pop()
                items.append(("S", i, ns_of(stack)))
                continue
            d = DECL.match(l)
            if d:
                cur = ["D", i, ns_of(stack), d.group(2), [l]]
                items.append(cur)
                continue
            items.append(("O", i, ns_of(stack)))
        elif cur is not None:
            cur[4].append(l)
    return items


def ns_of(stack):
    return ".".join(x for k, x in stack if k == "namespace" and x)


def main():
    dry = "--dry" in sys.argv
    skip = set()
    if "--skip" in sys.argv:
        skip = set(sys.argv[sys.argv.index("--skip") + 1].split(","))
    sub_path, it_path = os.path.join(OUT, "mo-27861.lean"), os.path.join(OUT, "inline_test.lean")
    sub, it = open(sub_path, encoding="utf-8").read(), open(it_path, encoding="utf-8").read()
    body = sub[len(HDR):]
    pre = it[:len(it) - len(body)]
    assert it.endswith(body)
    lines = body.split("\n")
    items = parse(lines)
    decls = [x for x in items if x[0] == "D"]
    groups = collections.defaultdict(list)
    for d in decls:
        groups["\n".join(d[4])].append(d)
    kill, opens = set(), collections.defaultdict(lambda: collections.defaultdict(set))  # line -> nsA -> names
    later_entries = collections.defaultdict(list)  # (nsB) -> list of (line, nsA, name, after_line)
    saved = 0
    for txt, g in groups.items():
        if len(g) < 2:
            continue
        keep = g[0]
        name = keep[3]
        if name in skip or "." in name:
            continue
        nsA = keep[2]
        for d in g[1:]:
            nsB = d[2]
            if nsB == nsA:
                continue
            for k in range(d[1], d[1] + len(d[4])):
                kill.add(k)
            saved += len(txt.encode()) + 1
            opens[d[1]][nsA].add(name)
            later_entries[nsB].append((nsA, name, d[1]))
    # re-open after structural lines that return to exactly nsB, after the deletion point
    for x in items:
        if x[0] != "S":
            continue
        for nsA, name, at in later_entries.get(x[2], []):
            if x[1] > at:
                opens[x[1] + 0.5][nsA].add(name)
    out = []
    for i, l in enumerate(lines):
        if i in opens:
            for nsA, ns in sorted(opens[i].items()):
                out.append("open " + nsA + " (" + " ".join(sorted(ns)) + ")")
        if i not in kill:
            out.append(l)
        if (i + 0.5) in opens:
            for nsA, ns in sorted(opens[i + 0.5].items()):
                out.append("open " + nsA + " (" + " ".join(sorted(ns)) + ")")
    nb = "\n".join(out)
    print(f"groups deduped, saved ~{saved // 1024} KiB; new size {len((HDR + nb).encode()) // 1024} KiB")
    if dry:
        return
    open(sub_path, "w", encoding="utf-8", newline="\n").write(HDR + nb)
    open(it_path, "w", encoding="utf-8", newline="\n").write(pre + nb)


if __name__ == "__main__":
    main()
