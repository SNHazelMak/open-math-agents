Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([160,100]);
# R(P) for kernel K: |Aut P| / |orbit of tuple of K-cosets of all pc generators|
VRel := function(P,K)
  local A,els,sets,perms,gens;
  A:=AutomorphismGroup(P);
  els:=AsSSortedList(P);
  gens:=GeneratorsOfGroup(P);
  sets:=List(gens,g->Set(AsList(RightCoset(K,g)),x->PositionSorted(els,x)));
  perms:=Group(List(GeneratorsOfGroup(A),f->Permutation(f,els)));
  return Size(A)/Length(Orbit(perms,sets,OnTuplesSets));
end;
# full admissibility of V (all elements)
VAdmissible := function(N,V,innset)
  local els,a,b,n,d,ok;
  els:=Filtered(AsList(V),a->a<>One(V));
  if ForAny(els,a->a in innset) then return false; fi;
  for a in els do for b in els do for n in AsList(N) do
    d:=n^-1*Image(a,n);
    if Image(b,d)<>d then return false; fi;
  od; od; od;
  return true;
end;
VGenOnly := function(N,V,innset)
  local els,a,b,n,d;
  els:=Filtered(AsList(V),a->a<>One(V));
  if ForAny(els,a->a in innset) then return false; fi;
  for a in els do for b in els do for n in GeneratorsOfGroup(N) do
    d:=n^-1*Image(a,n);
    if Image(b,d)<>d then return false; fi;
  od; od; od;
  return true;
end;
VCover := function(Q,x,y,N)
  local hq,VQ,vg,av,act,P0,iso,A;
  A:=Group(x,y);
  hq:=NaturalHomomorphismByNormalSubgroup(Q,Centre(Q));
  VQ:=Image(hq); vg:=SmallGeneratingSet(VQ);
  if Length(vg)<>2 then vg:=MinimalGeneratingSet(VQ); fi;
  av:=GroupHomomorphismByImages(VQ,A,vg,[x,y]);
  act:=CompositionMapping(av,hq);
  P0:=SemidirectProduct(Q,act,N); iso:=IsomorphismPcGroup(P0);
  return rec(P:=Image(iso),K:=Image(Embedding(P0,2)*iso),S:=Image(Embedding(P0,1)*iso));
end;
