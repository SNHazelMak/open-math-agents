# Local controls, not a witness search. Run from research/mo-163306.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c4/test1/lib.g");;

GammaO4:=X->CommutatorSubgroup(DerivedSubgroup(X),X);;
CheckTwoO4:=function(P,D,st)
 local p,m,B,H,F,W;
 p:=Polar4(P);m:=CD4(p,P);
 B:=Sub4(p,m.K);H:=Sub4(p,m.H);F:=Intersection(H,D);
 if ClosureGroup(B,D)<>P then return;fi;
 W:=Soc2(D);
 if Index(W,Centralizer(W,P))<>2 or Index(P,H)<>2 then return;fi;
 st[1]:=st[1]+1;
 Assert(0,ClosureGroup(F,W)=D and ClosureGroup(F,B)=H);
 Assert(0,DerivedSubgroup(H)=DerivedSubgroup(D));
 Assert(0,GammaO4(P)=GammaO4(H) and GammaO4(H)=GammaO4(D));
 if Size(GammaO4(P))>1 then st[2]:=st[2]+1;fi;
end;;

JoinO4:=function(P,D,st)
 local p,m,d,X,K,A,V,ab,q,S,T,Y,r,s,large,u,Qstar,even,j;
 p:=Polar4(P);m:=CD4(p,P);d:=CD4(p,D);
 if m.m<>d.m then return;fi;
 st[1]:=st[1]+1;
 X:=Sub4(p,d.H);K:=Sub4(p,d.K);A:=K;
 for q in List(d.mem,r->Sub4(p,r)) do
  if IsAbelian(q) then A:=ClosureGroup(A,q);fi;
 od;
 V:=A;ab:=Filtered(List(m.mem,r->Sub4(p,r)),IsAbelian);
 large:=false;u:=First(AsList(Soc2(D)),g->Index(P,Centralizer(P,g))=2);
 for q in ab do
  Assert(0,IsSubgroup(A,Intersection(q,X)));
  Y:=ClosureGroup(X,q);T:=ClosureGroup(V,q);
  r:=Length4(m.mem,d.H,Mask4(p,Y));s:=Length4(m.mem,Mask4(p,V),Mask4(p,T));
  Assert(0,Index(Y,X)=Index(q,Intersection(X,q)));
  if 2^r=Index(Y,X) then Assert(0,2^s=Index(T,V));else large:=true;fi;
  if u<>fail and not IsSubgroup(Centralizer(P,u),q) then
   even:=Centralizer(q,u);Qstar:=Centralizer(P,q);
   Assert(0,Index(q,even)=2 and Size(even)*Size(ClosureGroup(Qstar,u))=m.m);
   Assert(0,Mask4(p,even) in m.mem);
   Assert(0,Length4(m.mem,d.H,Mask4(p,ClosureGroup(X,even)))+1=r);
   st[2]:=st[2]+1;
  fi;
  V:=T;
 od;
 j:=Length4(m.mem,Mask4(p,A),Mask4(p,V));
 Assert(0,large=(Index(V,A)>2^j));
 if V<>A then st[3]:=st[3]+1;fi;
 if large then st[4]:=st[4]+1;fi;
end;;

JoinsO4:=function()
 local st,P,D,n,i;
 st:=[0,0,0,0];
 for n in [8,16,32] do for i in [1..NumberSmallGroups(n)] do
  P:=SmallGroup(n,i);
  for D in Concatenation(MaximalSubgroups(P),EvKernelsToC4(P)) do JoinO4(P,D,st);od;
 od;od;
 P:=Image(IsomorphismPcGroup(SylowSubgroup(GL(3,4),2)));
 D:=First(AllSubgroups(P),A->Size(A)=16 and IsElementaryAbelian(A));
 JoinO4(P,D,st);
 Assert(0,st[2]>0 and st[4]>0);
 Print("CD joins [equal weights,even cuts,strict joins,large steps] ",st,"\n");
end;;

PowersO4:=function()
 local a,G,Z,U,I,J,V,sub,st,m,i2,j2,z2,q,h,ext;
 st:=[0,0,0];
 for a in [[4,4,2,2],[8,8,2,2],[4,4,4,2,2]] do
  G:=AbelianGroup(IsPcGroup,a);sub:=GeneratorsOfGroup(G);
  q:=Length(a);
  Z:=Subgroup(G,Concatenation([sub[1]^2,sub[2]^2],sub{[3..q-2]}));
  I:=ClosureGroup(Z,Subgroup(G,[sub[1],sub[q-1]]));
  J:=ClosureGroup(Z,Subgroup(G,[sub[2],sub[q]]));
  U:=Soc2(I);V:=Soc2(J);
  Assert(0,Intersection(I,J)=Z and AbelianInvariants(I)=AbelianInvariants(J));
  Assert(0,Index(I,ClosureGroup(U,Z))=2 and Index(J,ClosureGroup(V,Z))=2);
  i2:=Agemo(I,2,1);j2:=Agemo(J,2,1);z2:=Agemo(Z,2,1);
  Assert(0,Index(i2,z2)=2 and Intersection(i2,j2)=z2);
  h:=LogInt(Exponent(I),2)-1;
  Assert(0,Agemo(I,2,h)<>Agemo(Z,2,h));
  ext:=Filtered(AsList(I),g->not g in ClosureGroup(U,Z));
  Assert(0,ForAll(ext,g->Order(g)=Exponent(I)));
  st[1]:=st[1]+1;st[2]:=st[2]+Length(ext);
  if Exponent(I)=Exponent(Z) then st[3]:=st[3]+1;fi;
 od;
 Print("centre powers [configurations,exterior elements,equal exponents] ",st,"\n");
end;;

TwoO4:=function()
 local a,c,Q,D,st,i,X,cd,m,P,Y;
 a:=GeneratorsOfGroup(FreeGroup(5));c:=SingleCollector(a,2);
 SetConjugate(c,3,1,a[3]*a[4]);SetConjugate(c,3,2,a[3]*a[5]);
 Q:=GroupByRws(c);D:=Subgroup(Q,Pcgs(Q){[3..5]});st:=[0,0];
 CheckTwoO4(Q,D,st);
 for i in [1..6] do
  X:=SmallGroup(32,i);cd:=Polar4(X);m:=CD4(cd,X);
  if SizeBlist(m.H)<>Size(X) then continue;fi;
  P:=DirectProduct(Q,X);Y:=ClosureGroup(Image(Embedding(P,1),D),Image(Embedding(P,2)));
  CheckTwoO4(P,Y,st);
 od;
 Assert(0,st[2]>0);
 Print("index-two tops [tests,nontrivial gamma3] ",st,"\n");
end;;

# Test the order drop without imposing the impossible kernel isomorphism.
DropO4:=function()
 local n,i,X,ms,D,C,E,d,w,t,st;
 st:=[0,0,0];
 for n in [8,16,32] do for i in [1..NumberSmallGroups(n)] do
  X:=SmallGroup(n,i);
  ms:=EvKernelsToC4(X);
  for D in ms do for C in List(EvTriples(X)[2],r->r[1]) do
   E:=ClosureGroup(C,D);if Index(X,E)<>2 then continue;fi;
   for w in Filtered(AsList(E),g->not g in C and Order(g)=2) do
    for t in Filtered(AsList(X),g->not g in E and IsOne(Comm(w,g))) do
     if w in D then d:=w;st[1]:=st[1]+1;
     else d:=w*t^2;st[2]:=st[2]+1;fi;
     Assert(0,d in D and not d in C and Order(d)<Order(t));
     if Order(d)>2 then st[3]:=st[3]+1;fi;
    od;
   od;
  od;od;
 od;od;
 Print("order drop [already in D,adjusted,output order > 2] ",st,"\n");
end;;

AffineActionO4:=function(g,v)
 local l;
 l:=List(g,r->Concatenation(r,[Zero(GF(2))]));
 Add(l,Concatenation(v,[One(GF(2))]));
 return l;
end;;

# On the translation subgroup (z,delta,u,p,b0,b1,r,h) the extra
# chain h -> r -> delta makes gamma3(N) exactly <delta>.
RanksO4:=function()
 local F,id,t,l,b,g,N,K,B,gg,st,H,rows,ranks,chars;
 F:=GF(2);id:=IdentityMat(8,F);t:=ShallowCopy(id);l:=ShallowCopy(id);
 t[3]:=id[3]+id[1];t[4]:=id[4]+id[2];t[5]:=id[5]+id[3];
 t[6]:=id[6]+id[4];t[7]:=id[7]+id[2];t[8]:=id[8]+id[7];
 l[4]:=id[4]+id[1];l[6]:=id[6]+id[3];
 Assert(0,t*l=l*t);
 g:=[AffineActionO4(t,Zero(id[1])),AffineActionO4(l,Zero(id[1]))];
 B:=List(id,v->AffineActionO4(id,v));
 Append(g,B{[1,2,3,4,7,8]});
 N:=Group(g);K:=Group(B[1],B[2]);
 Assert(0,GammaO4(N)=Group(B[2]));
 chars:=Tuples(Elements(F),2);st:=[];
 for b in [B[5],B[6],B[5]*B[6]] do
  gg:=Concatenation(g,[b]);H:=Group(gg);
  Assert(0,GammaO4(H)=K and IsSubgroup(Centre(H),K));
  Assert(0,ClosureGroup(GammaO4(N),CommutatorSubgroup(CommutatorSubgroup(Group(b),N),N))=K);
  rows:=List(gg,x->Concatenation(List(gg,y->List(gg,z->Comm(Comm(x,y),z)[9]{[1,2]}))));
  ranks:=List(chars,c->RankMat(List(rows,row->List(row,r->r*c))));
  Add(st,[Size(H),ranks,Number(ranks,k->k<=2)]);
 od;
 Assert(0,st[1][3]>st[2][3] and st[1][3]>st[3][3]);
 Print("triple rank [order,ranks,count <= 2] ",st,"\n");
end;;
TwoO4();
JoinsO4();
PowersO4();
DropO4();
RanksO4();
