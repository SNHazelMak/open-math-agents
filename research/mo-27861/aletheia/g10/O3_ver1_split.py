import os
d=r"C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-shiny-goggles\research\mo-27861\aletheia\g10"
rows=[l for l in open(os.path.join(d,"O3_ver1_gap_mine.txt")).read().split("\n") if l.strip()]
tmpl=open(os.path.join(d,"O3_ver1_recheck_tmpl.g")).read()
for k in (0,1):
    open(os.path.join(d,"O3_ver1_in%d.txt"%k),"w",newline="\n").write("\n".join(rows[k::2])+"\n")
    open(os.path.join(d,"O3_ver1_recheck%d.g"%k),"w",newline="\n").write(tmpl.replace("@K@",str(k)))
print(len(rows))
