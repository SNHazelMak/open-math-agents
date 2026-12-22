OnlyHalves:=true;;
Read("cosci/c1/test1/halves.g");;
Read("cosci/c1/test1/orbits.dat");;
R4:=AbelianGroup(IsPcGroup,[4,2,2,2]);;
g4:=IndependentGeneratorsOfAbelianGroup(R4);;
if Order(g4[1])<>4 then g4:=Concatenation(Filtered(g4,x->Order(x)=4),Filtered(g4,x->Order(x)=2));fi;
El4:=Elements(R4);;
Act4:=function(x,g) return [Image(g,x[1]),Image(g,x[2])];end;;
M4:=Group(g4{[2..4]});;N4:=Group(g4{[1,2]});;
AA4:=Stabilizer(AutomorphismGroup(R4),[M4,N4],Act4);;
Perm4:=function(f) return PermList(List(El4,x->Position(El4,Image(f,x))));end;;
RR4:=Group(List(GeneratorsOfGroup(AA4),Perm4));;
Assert(0,Size(RR4)=96);;
H4Side:=function(dat)
 local Y,V,M,N,D,X,t,d,x,y,r,q,id,iso,pre,A,gens,imgs,g,subs,L,pp,nr,maps;
 Y:=SmallGroup(128,dat[2]);V:=EvTriples(Y);
 M:=EvKernelsToC4(Y)[dat[3]]; N:=First(V[2],w->w[2]=dat[4])[1];
 D:=Intersection(M,N); X:=DerivedSubgroup(Y);
 Assert(0,Size(X)=4 and Size(D)=8 and IsSubgroup(D,X));
 q:=NaturalHomomorphismByNormalSubgroup(Y,X);r:=Image(q);
 t:=First(Pcgs(N),a->not a^2 in D);d:=First(Pcgs(D),a->not a in X);
 x:=First(Pcgs(M),a->not a in D);
 y:=First(Pcgs(M),a->not a in D and not a*x in D);
 iso:=GroupHomomorphismByImages(r,R4,List([t,d,x,y],z->Image(q,z)),g4);
 Assert(0,iso<>fail and IsBijective(iso));
 pre:=q*iso;
 A:=Stabilizer(AutomorphismGroup(Y),[M,N],Act4);
 gens:=[];
 for g in GeneratorsOfGroup(A) do
  imgs:=List([t,d,x,y],a->Image(pre,Image(g,a)));
  pp:=Perm4(GroupHomomorphismByImages(R4,R4,g4,imgs));Add(gens,pp);
 od;
 subs:=Group(Concatenation([()],gens));Assert(0,IsSubgroup(RR4,subs));
 return rec(Y:=Y,pre:=pre,A:=subs,key:=dat[1],M:=M,N:=N,data:=dat);
end;;
H4Glue:=function(a,b,perm)
 local Y,i,j,L,gs,Q,P,M,N,pr,Z,g,A,permimage,V;
 Y:=DirectProduct(a.Y,b.Y);i:=Embedding(Y,1);j:=Embedding(Y,2);
 permimage:=u->El4[Position(El4,Image(a.pre,u))^perm];
 gs:=List(Pcgs(a.Y),u->Image(i,u)*Image(j,PreImagesRepresentative(b.pre,permimage(u))));
 Append(gs,List(Pcgs(Kernel(b.pre)),v->Image(j,v)));
 Q:=Subgroup(Y,gs);Assert(0,Size(Q)=512);
 pr:=RestrictedMapping(Projection(Y,1),Q);
 M:=PreImage(pr,a.M);N:=PreImage(pr,a.N);
 Assert(0,Size(DerivedSubgroup(M))=4 and Size(DerivedSubgroup(N))=4 and Size(Intersection(DerivedSubgroup(M),DerivedSubgroup(N)))=1);
 V:=Filtered(MaximalSubgroups(Q),g->IsSubgroup(g,N));
 Assert(0,Length(V)=3 and Length(Set(V,AbelianInvariants))=1 and AbelianInvariants(M)=AbelianInvariants(N));
 return Concatenation([Q,M,N],V);
end;;
H4Double:=function(s)
 local i,j,S,T,L,rows,cnt,orbs,ds,c;
 S:=List(s[1],H4Side);T:=List(s[2],H4Side);
 Print("subgroups ",Collected(List(S,t->Size(t.A)))," ",Collected(List(T,t->Size(t.A))),"\n");
 rows:=[];
 for i in [1..Length(S)] do
  for j in [1..Length(T)] do
   if S[i].key<>T[j].key then continue;fi;
   ds:=DoubleCosets(RR4,S[i].A,T[j].A);
   Assert(0,Sum(ds,Size)=96);
   for c in ds do Add(rows,[i,j,Representative(c)]);od;
  od;
 od;
 Print("glue orbits ",Length(rows)," counts ",Collected(List(rows,x->x[1])),"\n");
 return [S,T,rows];
end;;
if not IsBound(OnlyGlue) then
 gdata4:=H4Double(small4);
 PrintTo("cosci/c1/test1/glue.dat","rows4:=",gdata4[3],";;\n");
fi;
