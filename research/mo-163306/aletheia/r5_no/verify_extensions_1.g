SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Check:=function(cond) if not cond then Error("failed control"); fi; end;;
Audit:=function(P,x,y,t,D)
 local M,N,H,F,R,J,A,G,c,e,U,B,L,C,W,k,T,lin,im,Q,u,s,V,m,z;
 M:=ClosureGroup(D,[x,y]); N:=ClosureGroup(D,t);
 Check(IsNormal(P,M) and IsNormal(P,N) and Intersection(M,N)=D);
 Check(Index(P,D)=16 and Index(M,D)=4 and Index(N,D)=4 and not t^2 in D and x^2 in D and y^2 in D);
 H:=DerivedSubgroup(M); F:=DerivedSubgroup(N); J:=Intersection(H,F); R:=ClosureGroup(H,F);
 Check(AbelianInvariants(H)=AbelianInvariants(F) and Size(H)=Size(F));
 G:=List([x,y,x*y],u->ClosureGroup(N,u)); A:=List(G,DerivedSubgroup); c:=List([x,y,x*y],u->Comm(u,t));
 Print("n=",Size(P)," H=",AbelianInvariants(H)," |J|=",Size(J)," G' sizes=",List(A,Size)," LCS=",List(G,g->List(LowerCentralSeries(g),Size)),"\n");
 if Size(P)<=256 then Print("  P=",IdGroup(P),", M,N=",List([M,N],IdGroup),"\n"); fi;
 if IsCyclic(H) then
   e:=Size(H);
   Check(ForAll(c,z->z^2 in R and z in Centralizer(P,R)));
   Check(c[1]*c[2]/c[3] in R);
   if Size(J)>1 then
     T:=Subgroup(P,[First(Elements(J),z->Order(z)=2)]);
     Check(ForAll(c,z->z^e in T) and c[1]^e*c[2]^e=c[3]^e);
     if ForAll(c,z->z^e=One(P)) then
       Check((c[1]^(e/2)*c[2]^(e/2)/c[3]^(e/2)) in T);
       Check(ForAll([1..3],k->Subgroup(P,List(Elements(A[k]),z->z^(e/2)))=ClosureGroup(T,c[k]^(e/2))));
     fi;
   else
     Check(IsAbelian(D) and Centralizer(M,H)=ClosureGroup(D,y));
     Check(Size(CommutatorSubgroup(H,M))=e/2 and Size(CommutatorSubgroup(F,N))=e/2);
     Check(Size(CommutatorSubgroup(D,Group(y)))<=2);
     Check(Size(A[2])<=4*e and Size(A[1])>=e^2/2 and Size(A[3])>=e^2/2);
     Check(Length(Set(List(A,Size)))>1);
   fi;
 else
   Check(AbelianInvariants(H)=[2,2] and NilpotencyClassOfGroup(M)=3 and NilpotencyClassOfGroup(N)=3);
   if Size(J)=2 then
     Check(LowerCentralSeries(M)[3]=J and LowerCentralSeries(N)[3]=J);
     Check(ForAll(G,g->IsSubset(LowerCentralSeries(g)[3],J) and IsSubset(J,LowerCentralSeries(g)[4])));
     Check(ForAny(G,g->LowerCentralSeries(g)[3]=J or LowerCentralSeries(g)[4]=J));
   else
     Check(IsAbelian(D) and IsAbelian(R) and Exponent(R)=2);
     U:=ClosureGroup(M,t^2);
     Check(IsSubset(R,DerivedSubgroup(U)) and t^2 in Centralizer(P,R) and t^4 in Centre(P));
     Check(NilpotencyClassOfGroup(U)<=3);
     V:=GeneratorsOfGroup(U);
     Check(ForAll(Elements(U),a->ForAll(V,b->(a*b)^4=a^4*b^4)));
     B:=Centralizer(M,H);
     Check(B=ClosureGroup(D,y) and IsSubset(Centre(M),CommutatorSubgroup(D,M)));
     Check(Comm(x^2,y)<>One(P) and Comm((x*t^2)^2,y)<>One(P));
     Check(ForAll(Elements(U),a->Order(a)<>2 or a in Centralizer(P,H)));
     Print("  outside involutions=",List(G,g->Number(Elements(g),z->Order(z)=2 and not z in N)),"\n");
   fi;
 fi;
end;;
Make:=function(i)
 local L,x,y,t,d,h,f,j,a,b,r,Q,ep,g,D,s,z;
 L:=FreeGroup(9); x:=L.1; y:=L.2; t:=L.3; d:=L.4; h:=L.5; f:=L.6; j:=L.7; a:=L.8; b:=L.9;
 if i=1 then
   r:=[a,b,h^2,f^2,j^2,d^2/(h*f),x^2/f,y^2,t^4,Comm(h,f),Comm(h,d)/j,Comm(f,d)/j,
       Comm(h,x)/j,Comm(f,x),Comm(h,t),Comm(f,t)/j,Comm(d,x)/h,Comm(d,t)/f,Comm(x,t)/(h*f)];
   for s in [j,y] do Append(r,List(GeneratorsOfGroup(L),z->Comm(s,z))); od;
 else
   r:=[j,Comm(x,t),Comm(x,d),Comm(x,f),Comm(y,t),Comm(y,d),Comm(y,f),x^4,t^4,Comm(h,t),Comm(h,d),Comm(h,f),
       Comm(h,y),Comm(f,d),Comm(y,x)/h,Comm(d,t)/f];
   if i in [2,3] then
     Append(r,[y^2,d^2,h^2,f^2,a^2,b^2,Comm(h,x)/a,Comm(f,t)/b]);
     for s in [a,b] do Append(r,List(GeneratorsOfGroup(L),z->Comm(s,z))); od;
     if i=3 then Add(r,a/b); fi;
   else
     Append(r,[a,b,y^2/h,d^8,h^8,f^8,h^x/h^3,f^t/f^3]);
     if i=5 then Add(r,h^4/f^4); fi;
   fi;
 fi;
 Q:=L/r; ep:=EpimorphismPGroup(Q,2,7); g:=List(GeneratorsOfGroup(Q),z->Image(ep,z));
 D:=Subgroup(Image(ep),Concatenation(g{[4..9]},[g[1]^2,g[2]^2]));
 Audit(Image(ep),g[1],g[2],g[3],D);
end;;
for i in [1..5] do Make(i); od;
QUIT;
