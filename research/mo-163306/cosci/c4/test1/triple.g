Read("cosci/c4/test1/lib.g");;
Triple4:=function(p,D,G,st)
 local W,N,s,gs,c,d,h,k,j,ratio,a,r,Y,L,J,m,ok;
 W:=Soc2(D);
 if Index(W,Centralizer(W,p.P))<>2 or not ForAll(G,y->Index(W,Centralizer(W,y))=2) then return;fi;
 c:=CD4(p,p.P);d:=CD4(p,D);gs:=List(G,g->CD4(p,g));
 Assert(0,ForAll(gs,g->g.m=d.m));
 ratio:=c.m/d.m;
 h:=Sub4(p,c.H);k:=Sub4(p,c.K);
 Assert(0,Index(k,Intersection(k,D))<>2);
 j:=Number(gs,g->g.H<>d.H);
 if j=3 then
  a:=List(gs,g->Sub4(p,g.K));L:=List(gs,g->Sub4(p,g.H));
  for r in [1..3] do
   Assert(0,CommutatorSubgroup(a[r],G[r])=CommutatorSubgroup(Sub4(p,d.K),D));
  od;
  if Length(Set(a))=1 then
   Assert(0,ratio in [2,4]);
   if ratio=2 then Assert(0,k=a[1] and h=ClosureGroup(L[1],L[2]));fi;
  else
   Assert(0,Length(Set(a))=3 and ratio=1 and Index(Sub4(p,d.K),Intersection(a))=8);
   Y:=ClosureGroup(ClosureGroup(L[1],L[2]),L[3]);
   Assert(0,Index(Y,Sub4(p,d.H))=8 and IsSubset(h,Y));
   Assert(0,IsSubset(CommutatorSubgroup(Sub4(p,d.K),D),CommutatorSubgroup(W,p.P)));
  fi;
 else Assert(0,ratio=1);fi;
 Add(st,[j,ratio]);
end;;
# Elementary modules acting as controls only; all abelianizations have exponent two.
TripleExamples4:=function()
 local i,a,c,P,D,p,G,s,j,trs,L,nn;
 for i in [1,2,3] do
  if i=1 then nn:=5;trs:=[[3,1,4],[3,2,5]];
  elif i=2 then nn:=6;trs:=[[3,1,4],[3,2,5],[2,1,6]];
  else nn:=8;trs:=[[4,1,7],[4,2,8],[4,3,7,8],[5,2,8],[6,3,7,8]];fi;
  a:=GeneratorsOfGroup(FreeGroup(nn));c:=SingleCollector(a,2);
  for j in trs do SetConjugate(c,j[1],j[2],a[j[1]]*Product(a{j{[3..Length(j)]}}));od;
  P:=GroupByRws(c);a:=Pcgs(P);
  if i<3 then D:=Subgroup(P,a{[3..nn]});else D:=Subgroup(P,Concatenation([a[1]*a[2]*a[3]],a{[4..nn]}));fi;
  G:=Filtered(MaximalSubgroups(P),g->IsSubset(g,D));p:=Polar4(P);s:=[];
  Triple4(p,D,G,s);Assert(0,s=[[3,[4,2,1][i]]]);
  Print("module ",IdGroup(P)," ",s,"\n");
 od;
end;;
TripleExamples4();
TripRun4:=function(n,ids,cap)
 local i,t,P,tt,p,s,r,count;
 t:=Runtime();s:=[];count:=0;
 for i in ids do
  if Runtime()-t>cap then break;fi;
  if IsInt(i) then P:=SmallGroup(n,i);
  else P:=DirectProduct(SmallGroup(i[1],i[2]),CyclicGroup(IsPcGroup,n/i[1]));fi;
  if IsAbelian(P) or Length(AbelianInvariants(P))>5 then continue;fi;
  tt:=EvTriples(P);p:=Polar4(P);count:=count+1;
  for r in tt[2] do Triple4(p,r[1],tt[1]{r[2]},s);od;
 od;
 Print("order ",n," visited ",count," local rank-one tests ",Collected(s),"\n");
end;;
for n4 in [16,32,64] do TripRun4(n4,[1..NumberSmallGroups(n4)],26000);od;
for n4 in [128,256,512] do
 ids4:=List(Filtered([1..51],j->not IsAbelian(SmallGroup(32,j))),j->[32,j]);
 if n4<512 then Append(ids4,Archive2(n4));else Append(ids4,List([0..60],i->1+9973*i));fi;
 TripRun4(n4,ids4,30000);
od;
