SizeScreen([4000,24]);
LoadPackage("smallgrp");
cnt:=[0,0,0,0];
CTTest:=function(G,B)
  local U,S,H,G0,B0,m,ok,b,s,found,S2U,g;
  H:=Centralizer(G,B);
  if H=G then return; fi;
  U:=Centralizer(B,G);
  if Exponent(U)>2 then return; fi;
  S:=ClosureGroup(ClosureGroup(U,Agemo(B,2)),CommutatorSubgroup(B,G));
  if not IsCyclic(S/U) or Size(S)/Size(U)<4 then return; fi;
  # weak fixed-index bound
  for g in G do
    if not g in H and Size(CommutatorSubgroup(B,Group(g)))<4 then return; fi;
  od;
  cnt[1]:=cnt[1]+1;
  # (1) Omega_1(S)=U
  if Group(Filtered(Elements(S),x->x^2=One(G)))<>U then Print("FAIL1 ",IdGroup(G),"\n"); fi;
  # (2) B0 translates act through U
  S2U:=ClosureGroup(U,Agemo(S,2));
  B0:=Filtered(Elements(B),b->b^2 in S2U);
  if not Index(B,Group(Concatenation(B0,[One(G)])))<=2 then Print("FAIL2a\n"); fi;
  for b in B0 do
    found:=false;
    for s in S do
      if IsSubgroup(U,CommutatorSubgroup(Group(b*s^-1),G)) then found:=true; break; fi;
    od;
    if not found then Print("FAIL2 ",IdGroup(G),"\n"); fi;
  od;
  if Size(Group(Concatenation(B0,[One(G)])))<Size(B) then cnt[2]:=cnt[2]+1; fi;
  # (3) G0 = C_G(S/U) acts through U and centralizes S, when B0<>B
  G0:=Filtered(Elements(G),g->ForAll(GeneratorsOfGroup(S),x->x^-1*x^g in U));
  G0:=Group(Concatenation(G0,[One(G)]));
  if Size(Group(Concatenation(B0,[One(G)])))<Size(B) then
    if not IsSubgroup(U,CommutatorSubgroup(B,G0)) then Print("FAIL3 ",IdGroup(G),"\n"); fi;
    if not IsSubgroup(Centralizer(G,S),G0) then Print("FAIL3b ",IdGroup(G),"\n"); fi;
    cnt[3]:=cnt[3]+1;
  fi;
end;
for n in [16,32,64,128] do
  for i in [1..NrSmallGroups(n)] do
    if n=128 and i mod 8<>0 then continue; fi;
    G:=SmallGroup(n,i);
    if IsAbelian(G) then continue; fi;
    for B in List(NormalSubgroups(G)) do
      if IsAbelian(B) and Size(B)>=8 then CTTest(G,B); fi;
    od;
  od;
  Print(n," ",cnt,"\n");
od;
QUIT;
