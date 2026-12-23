SizeScreen([4000,24]);;
TR:=[[2,1,7],[3,1,6],[3,2,7],[4,3,8],[5,1,11],[5,3,10],[6,2,10],[7,1,10],[8,3,11],[9,4,11],[4,1,12],[6,3,12]];;
# mods: list of [j,k] : a[j]^y gets extra factor (a[k] if k>0) * c
Build:=function(mods)
  local F,a,c,i,tr,v,m,j;
  F:=FreeGroup(13); a:=GeneratorsOfGroup(F);
  c:=SingleCollector(a,2);
  SetPower(c,1,a[6]); SetPower(c,3,a[9]);
  for i in [2,4,6,9] do SetPower(c,i,a[12]); od;
  for tr in TR do SetConjugate(c,tr[1],tr[2],a[tr[1]]*a[tr[3]]); od;
  for m in mods do
    j:=m[1]; tr:=First(TR,x->x[1]=j and x[2]=2);
    if tr=fail then v:=a[j]; else v:=a[j]*a[tr[3]]; fi;
    if m[2]>0 then v:=v*a[m[2]]; fi;
    SetConjugate(c,j,2,v*a[13]);
  od;
  if not IsConfluent(c) then return fail; fi;
  return GroupByRws(c);
end;;
MaxAb:=X->Collected(List(MaximalSubgroups(X),H->AbelianInvariants(H)));;
EVEN:=[ [ [ 2, 2, 2, 2, 2, 4 ], 1 ], [ [ 2, 2, 2, 2, 4 ], 4 ], [ [ 2, 2, 2, 4 ], 24 ], [ [ 2, 2, 4, 4 ], 2 ] ];;
St:=rec(tried:=0,conf:=0,ord:=0,Geq:=0,GeqMN:=0,Geven:=0);;
Res:=[];;
TryMods:=function(mods)
  local P,a,M,N,G,S,sM,sN;
  St.tried:=St.tried+1;
  P:=Build(mods); if P=fail then return; fi; St.conf:=St.conf+1;
  if Size(P)<>8192 then return; fi; St.ord:=St.ord+1;
  a:=Pcgs(P);
  M:=Subgroup(P,a{[1,2,4,5,6,7,8,10,11,12,13]}); N:=Subgroup(P,a{[3..13]});
  G:=List([a[1],a[2],a[1]*a[2]],v->ClosureGroup(N,v));
  S:=List(G,MaxAb);
  if Length(Set(S))=1 then St.Geq:=St.Geq+1;
    sM:=MaxAb(M); sN:=MaxAb(N);
    if sM=sN then St.GeqMN:=St.GeqMN+1; Print("SURV ",mods," ",S[1]=EVEN,"\n"); Add(Res,mods); fi;
  fi;
end;;
U:=[4..12];; st:=Runtime();;
for s in Combinations(U,1) do TryMods(List(s,j->[j,0])); od;
for s in Combinations(U,2) do TryMods(List(s,j->[j,0])); od;
for s in Combinations(U,3) do if Runtime()-st>500000 then break; fi; TryMods(List(s,j->[j,0])); od;
Print("plain ",St," cpu ",Runtime()-st,"\n");
for j in U do for k in [j+1..13] do if Runtime()-st>800000 then break; fi; TryMods([[j,k]]); od; od;
Print("DONE ",St," cpu ",Runtime()-st,"\n");
QUIT;
