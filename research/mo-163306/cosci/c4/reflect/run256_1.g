DoH567:=false;;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c4/reflect/lib.g");;
ids:=[];;
for p in ["/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/search/out/pair_8_w0.txt","/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/search/out/pair_8_w1.txt"] do
  for l in SplitString(StringFile(p),"\n") do
    if StartsWith(l,"PAIR 8 ") then Add(ids,Int(SplitString(l," ")[3])); fi;
  od;
od;
ids:=Set(ids);; Print("n ids ",Length(ids),"\n");
ids:=Concatenation([1736,3755],ids);;
ids:=ids{Filtered([1..Length(ids)],j->j mod 4=1 mod 4)};;
ScreenRange(256,ids,760000);
QUIT;
