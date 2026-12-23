Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
# independent relative-automorphism count: filter all automorphisms (or stabiliser chain if huge)
VRel := function(P,K)
  local B,H,x;
  B:=AutomorphismGroup(P);
  H:=B;
  for x in MinimalGeneratingSet(P) do
    H:=Stabilizer(H,AsSet(RightCoset(K,x)),OnSets);
  od;
  return Size(H);
end;;
VRelPerm := function(P,K)
  local iso,Pp,Kp,B,gens;
  iso:=IsomorphismPermGroup(P); Pp:=Image(iso); Kp:=Image(iso,K);
  Pp:=Group(SmallGeneratingSet(Pp)); Kp:=Image(iso,K);
  B:=AutomorphismGroup(Pp);
  gens:=SmallGeneratingSet(Pp);
  return Number(AsList(B),a->ForAll(gens,x->Image(a,x)/x in Kp));
end;;

