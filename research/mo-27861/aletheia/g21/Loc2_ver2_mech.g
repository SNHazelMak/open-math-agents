Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
# Mechanism test of Loc2 step 3 on uniform quotients of the scaled Heisenberg lattice
# L=p*span(x,y,z), [x,y]=z: G_i = U/U^{p^i}. sigma = (-1)^deg, lambda(a)=1.
HasCentrelessD := function(A,p)
  local P, r, inv, t;
  inv := Filtered(AsList(Centralizer(A, One(A))), x -> Order(x)=2);
  for r in SylowSubgroup(A,p) do
    if Order(r)=p then
      for t in inv do
        if r^t = r^-1 then return true; fi;
      od;
    fi;
  od;
  return false;
end;
for p in [3,5] do
 for i in [2,3] do
  F := FreeGroup("a","b","c");; a:=F.1;; b:=F.2;; c:=F.3;;
  q := p^i;
  G := F/[a^q,b^q,c^q,Comm(a,c),Comm(b,c),Comm(a,b)/c^p];;
  G := Image(IsomorphismPcGroup(G));;
  gens := MinimalGeneratingSet(G);;
  # recover a,b,c images
  hom := IsomorphismPcGroup(F/[a^q,b^q,c^q,Comm(a,c),Comm(b,c),Comm(a,b)/c^p]);;
  Fq := Source(hom);; A1:=Image(hom,Fq.1);; B1:=Image(hom,Fq.2);; C1:=Image(hom,Fq.3);;
  G := Image(hom);;
  z := C1^(p^(i-1));;
  sig := GroupHomomorphismByImages(G,G,[A1,B1,C1],[A1^-1,B1^-1,C1]);;
  t := GroupHomomorphismByImages(G,G,[A1,B1,C1],[A1*z,B1,C1]);;
  Print("p=",p," i=",i," |G|=",p,"^",Log(Size(G),p),
    " sig bij ",IsBijective(sig)," t bij ",IsBijective(t),
    " ord sig ",Order(sig)," ord t ",Order(t),
    " sts=t^-1 ",sig*t*sig = t^-1, " z central ",z in Center(G),"\n");
  if p=3 and i=2 then
    H := G;
    for lev in [1..3] do
      H := AutSucc(H);
      Print("  level ",lev," |Aut^n|=",Size(H)," centrelessD6 ",HasCentrelessD(H,p),
            " iso G ",Size(H)=Size(G) and IsomorphismGroups(H,G)<>fail,"\n");
    od;
  fi;
 od;
od;
# Negative control: p=2 analogue: sigma then commutes with t (inversion trivial on order-2), no dihedral of order 4 centreless.
Print("done\n");
