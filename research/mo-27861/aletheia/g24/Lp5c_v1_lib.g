Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;
Reset(GlobalMersenneTwister,777);;

# Verifier's own exact elementary rank: a maximum elementary E contains Omega1(Z(C));
# if E is not central it lies in C_C(x) for a noncentral x of order p in E.
VRank:=function(G)
  local p,best,memo,go;
  p:=PrimePGroup(G);
  best:=0; memo:=[];
  go:=function(C)
    local cc,x,D;
    best:=Maximum(best,LogInt(Size(Omega(Centre(C),p,1)),p));
    if IsAbelian(C) then return; fi;
    for cc in ConjugacyClasses(C) do
      x:=Representative(cc);
      if Order(x)=p and Size(cc)>1 then
        D:=Centralizer(C,x);
        # memo holds only fully explored subgroups (never an ancestor still on the stack)
        if Size(D)>p^(best) and not ForAny(memo,H->Size(H)>=Size(D) and IsSubgroup(H,D)) then
          go(D); Add(memo,D);
        fi;
      fi;
    od;
  end;
  go(G);
  return best;
end;;

# Witness search: random greedy elementary subgroups; returns largest rank found.
VGreedy:=function(G,tries)
  local p,i,E,C,x,n,bst;
  p:=PrimePGroup(G); bst:=0;
  for i in [1..tries] do
    E:=Omega(Centre(G),p,1); C:=G; n:=0;
    while n<25 do
      x:=Random(C);
      if not IsOne(x) then x:=x^(Order(x)/p); fi;
      if not x in E then E:=ClosureGroup(E,x); C:=Centralizer(C,x); n:=0; else n:=n+1; fi;
    od;
    if not IsElementaryAbelian(E) then Error("bad witness"); fi;
    bst:=Maximum(bst,LogInt(Size(E),p));
  od;
  return bst;
end;;

VData:=function(G,a)
  return [Size(G),a,NilpotencyClassOfGroup(G),Size(Centre(G)),RankPGroup(G)];
end;;

# P(k,D,e): base F2[t]/(t^k), x acts by 1+t, x^D = e*t^(k-1). Built by fp p-quotient.
VCover:=function(k,D,e)
  local F,g,x,b,rels,i,j,epi,P;
  F:=FreeGroup(k+1); g:=GeneratorsOfGroup(F); x:=g[1]; b:=g{[2..k+1]};
  rels:=[];
  for i in [1..k] do Add(rels,b[i]^2); for j in [i+1..k] do Add(rels,Comm(b[i],b[j])); od; od;
  for i in [1..k-1] do Add(rels,b[i]^x/(b[i]*b[i+1])); od;
  Add(rels,b[k]^x/b[k]);
  if e=1 then Add(rels,x^D/b[k]); else Add(rels,x^D); fi;
  epi:=EpimorphismPGroup(F/rels,2,64);
  P:=Image(epi);
  if Size(P)<>D*2^k then Error("cover size"); fi;
  return P;
end;;

# Self-check of VRank against brute force over subgroup classes (orders 16, 32, 27, 81).
VRankSelfTest:=function()
  local n,i,G,bf;
  for n in [16,32,27,81] do
    for i in [1..NrSmallGroups(n)] do
      G:=SmallGroup(n,i);
      bf:=Maximum(List(Filtered(List(ConjugacyClassesSubgroups(G),Representative),IsElementaryAbelian),H->LogInt(Size(H),PrimePGroup(G))));
      if VRank(G)<>bf then Error("VRank selftest ",[n,i]); fi;
    od;
  od;
  Print("VRANK SELFTEST OK\n");
end;;
VRankSelfTest();
