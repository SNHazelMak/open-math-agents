Read("cosci/c4/test1/lib.g");;
Section4:=function(p,D,G,st)
 local P,m,d,F,T,W,H,K,S,L,h,w,j,x,xx,q,b,c,v,k,z,I,B,g,gs;
 P:=p.P;m:=CD4(p,P);d:=CD4(p,D);
 st[1]:=st[1]+1;
 if m.m=d.m then
  st[2]:=st[2]+1;
  Assert(0,Length4(m.mem,m.K,m.H)=Length4(d.mem,d.K,d.H)+2*Length4(m.mem,d.H,m.H));
  q:=SizeBlist(m.H)/SizeBlist(d.H);
  if q=4 and Length4(m.mem,d.H,m.H)=1 then
   st[3]:=st[3]+1;
   H:=Sub4(p,m.H);L:=Sub4(p,d.H);S:=Sub4(p,d.K);
   Assert(0,IsNormal(H,L));
   for z in RightTransversal(H,L) do
    if not z in L then Assert(0,Index(S,Centralizer(S,z))=4);fi;
   od;
   if IsElementaryAbelian(S) then
    st[4]:=st[4]+1;Assert(0,IsElementaryAbelian(H/L));
   fi;
  fi;
 fi;
 if Length(G)<>3 then return;fi;
 W:=Soc2(D);
 if not ForAll(G,g->Index(W,Centralizer(W,g))=2) or Index(W,Centralizer(W,P))<>2 then return;fi;
 st[5]:=st[5]+1;
 K:=Sub4(p,m.K);H:=Sub4(p,m.H);S:=Sub4(p,d.K);L:=Sub4(p,d.H);
 if Size(ClosureGroup(D,K))<>Size(P) then return;fi;
 st[6]:=st[6]+1;
 T:=Intersection(K,D);F:=Intersection(H,D);
 Assert(0,m.m=4*d.m and IsSubset(L,ClosureGroup(F,W)) and IsSubset(ClosureGroup(T,W),S)
   and Index(H,F)=4 and Index(ClosureGroup(F,W),F)=2);
 Assert(0,Set(m.mem,a->Mask4(p,ClosureGroup(Intersection(Sub4(p,a),D),W)))=
  Filtered(d.mem,a->In4(Mask4(p,ClosureGroup(T,W)),a) and In4(a,Mask4(p,ClosureGroup(F,W)))));
 for g in G do
  c:=CD4(p,g);
  Assert(0,c.m=d.m and Sub4(p,c.K)=Intersection(T,S) and Sub4(p,c.H)=ClosureGroup(L,Intersection(K,g)));
 od;
end;;
SectionRun4:=function(n,ids,cap)
 local P,p,i,st,t,seen,tt,row,D,g,X,G,y;
 t:=Runtime();seen:=0;st:=[0,0,0,0,0,0];
 for i in ids do
  if Runtime()-t>cap then break;fi;
  if IsInt(i) then P:=SmallGroup(n,i);
  else P:=DirectProduct(SmallGroup(i[1],i[2]),CyclicGroup(IsPcGroup,n/i[1]));fi;
  if IsAbelian(P) or Length(AbelianInvariants(P))>5 then continue;fi;
  seen:=seen+1;p:=Polar4(P);tt:=EvTriples(P);
  for row in tt[2] do Section4(p,row[1],tt[1]{row[2]},st);od;
  for D in EvKernelsToC4(P) do Section4(p,D,[],st);od;
 od;
 Print("section order ",n," visited ",seen," [sections,equal,cover4,elementary,rank1,escapingK] ",st," ms ",Runtime()-t,"\n");
end;;
if not IsBound(SkipSec4) then
for n4 in [16,32,64] do SectionRun4(n4,[1..NumberSmallGroups(n4)],30000);od;
for n4 in [128,256,512] do
 ids4:=List(Filtered([1..51],j->not IsAbelian(SmallGroup(32,j))),j->[32,j]);
 if n4<512 then Append(ids4,Archive2(n4));else Append(ids4,List([0..60],i->1+9973*i));fi;
 SectionRun4(n4,ids4,55000);
od;
fi;
