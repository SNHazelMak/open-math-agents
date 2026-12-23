import sys, io
SK = r"C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-shiny-goggles\research\mo-27861\lean\Skeleton.lean"
def lines():
    return open(SK, encoding="utf-8").read().replace("\r\n", "\n").split("\n")
def rng(a, b):
    L = lines(); return "\n".join(L[a-1:b]) + "\n"
def defs():
    s = open(SK, encoding="utf-8").read().replace("\r\n", "\n")
    return s[s.index("-- BEGIN DEFS"):s.index("-- END DEFS") + len("-- END DEFS")]
if __name__ == "__main__":
    out = sys.argv[1]
    parts = []
    for p in sys.argv[2:]:
        parts.append(open(p, encoding="utf-8").read().replace("\r\n", "\n"))
    src = "import Mathlib\n\n" + defs() + "\n\n" + "\n".join(parts) + "\nend MO27861Skel\n"
    open(out, "w", encoding="utf-8", newline="\n").write(src)
