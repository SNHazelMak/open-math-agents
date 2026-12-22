LoadPackage("autpgrp");;
Read("C:/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g16/C6_searchlib.g");;
# Part A: decode correctness of author's pcgs-exponent decoding
DecOK := function(a,b)
  local A,pcgs,g,v,w;
  A:=AbelianGroup(IsPcGroup,[2^a,2^b]); pcgs:=Pcgs(A);
  if Order(A.1)<>2^a or Order(A.2)<>2^b or Size(A)<>2^(a+b) then return false; fi;
  for g in Elements(A) do
    v:=ExponentsOfPcElement(pcgs,g);
    w:=A.1^Sum([1..a],i->v[i]*2^(i-1))*A.2^Sum([1..b],i->v[a+i]*2^(i-1));
    if w<>g then return false; fi;
  od;
  return true;
end;
for q in [2,4] do for b in [1..3] do for m in [9..12] do
  a:=m-LogInt(q,2)-b; Print("DEC a=",a," b=",b," ",DecOK(a,b),"\n");
od; od; od;
for n in [5..11] do
  A:=CyclicGroup(IsPcGroup,2^n); pcgs:=Pcgs(A);
  Print("DECMETA n=",n," ",ForAll(Elements(A),g->A.1^Sum([1..n],i->ExponentsOfPcElement(pcgs,g)[i]*2^(i-1))=g),"\n");
od;
QUIT;
