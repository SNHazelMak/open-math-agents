SkipSec4:=true;;
Read("cosci/c4/test1/sections.g");;
# A local section testing properness of the interval, not a candidate:
# all abelianization generators have order two.
Proper4:=function()
 local a,c,P,D,p,m,d,st,T,W,G,t,j;
 a:=GeneratorsOfGroup(FreeGroup(7));c:=SingleCollector(a,2);
 for j in [[3,1,6],[3,2,7],[5,4,6],[4,1,7]] do
  SetConjugate(c,j[1],j[2],a[j[1]]*a[j[3]]);
 od;
 P:=GroupByRws(c);D:=Subgroup(P,Pcgs(P){[3..7]});
 p:=Polar4(P);m:=CD4(p,P);d:=CD4(p,D);st:=[0,0,0,0,0,0];
 G:=Filtered(MaximalSubgroups(P),g->IsSubset(g,D));
 Section4(p,D,G,st);
 T:=Intersection(Sub4(p,m.K),D);W:=Soc2(D);
 Assert(0,st[6]=1 and IsElementaryAbelian(P/DerivedSubgroup(P)) and SizeBlist(d.H)>Size(ClosureGroup(T,W)) and m.H=m.K);
 Print("proper section ",IdGroup(P)," sizes [P,D,K_M=H_M,K_D,H_D,TW] ",
 [Size(P),Size(D),SizeBlist(m.K),SizeBlist(d.K),SizeBlist(d.H),Size(ClosureGroup(T,W))]," stats ",st,"\n");
end;;
Proper4();
