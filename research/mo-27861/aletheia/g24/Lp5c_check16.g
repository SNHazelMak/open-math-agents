Read("Lp5c_check.g");;
# Lengthen one generator direction by a cyclic pullback; one kernel per line.
Odd16:=function(id,cnt)
  local P,pair,K,D,C,g,h,gs,x,dirs,v,E,L,H,a,rc;
  P:=SmallGroup(729,id);
  if RankPGroup(P)<>2 or NilpotencyClassOfGroup(P)<3 then return; fi;
  gs:=MinimalGeneratingSet(P);
  C:=CyclicGroup(IsPcGroup,81);
  D:=DirectProduct(P,C); g:=Embedding(D,1); h:=Embedding(D,2);
  x:=Image(h,First(GeneratorsOfGroup(C),z->Order(z)=81));
  dirs:=[[1,0],[1,1],[1,2],[0,1]];
  for v in dirs do
    E:=List([1,2],i->Image(g,gs[i])*x^v[i]);
    L:=Subgroup(D,E);
    if Size(L)<>19683 then
      L:=ClosureGroup(L,x^3);
    fi;
    if Size(L)<>19683 then ScreenFail("pullback size"); fi;
    K:=Subgroup(P,Filtered(Elements(P),z->Image(g,z) in L));
    if Size(K)<>243 then ScreenFail("kernel size"); fi;
    a:=Rank5(K,3,infinity)+1;
    if Rank5(L,3,a+1)<>a then ScreenFail("pullback rank"); fi;
    rc:=Inspect5(L,3,[id,v]);
    cnt[rc]:=cnt[rc]+1;
    Print("PULLBACK ",[id,v]," ",Data5(L,a)," r=",RankPGroup(Centre(L))," rc=",rc,"\n");
    if rc=11 then Print("SURVIVOR ",id," ",v,"\n"); fi;
  od;
end;;
cnt16:=List([1..11],i->0);;
for i16 in [31,41,46,50,53,69,90,92,135,173,178,181,183,184,186,209,211,213,215,224,232,234,351,361,362,363,377,387,414,467] do Odd16(i16,cnt16); od;
Print("TOTAL ",cnt16,"\n");
ScreenPass();
