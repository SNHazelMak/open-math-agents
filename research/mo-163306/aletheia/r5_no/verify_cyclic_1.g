SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Check:=function(cond) if not cond then Error("failed control"); fi; end;;
BuildControl:=function(kind)
 local L,t,x,y,d,h,f,r,z,g,u,Q,ep,P,M,N,D,H,F,R,J,G,A,C,probes,s,i,w,B,T,k,cf,vals,ds,ys,gs,qs,ids,c4;
 L:=FreeGroup(6); t:=L.1; x:=L.2; y:=L.3; d:=L.4; h:=L.5; f:=L.6;
 r:=[h^4,f^4,Comm(h,f),Comm(t,h),Comm(x,f),Comm(y,f),Comm(y,h),Comm(y,d)];
 if kind=9 then Add(r,Comm(y,t)/h^2); else Add(r,Comm(y,t)); fi;
 if kind<>1 then Append(r,[Comm(d,h),Comm(d,f)]); fi;
 if kind=1 then
   Append(r,[t^4,x^2/h,y^2,d^2,h^2/f^2,h^d*h,f^d*f,Comm(t,f),Comm(x,h),Comm(d,t)/f,Comm(d,x)/h,Comm(x,t),Comm(x,y)]);
 elif kind=2 then
   r:=[d^8,h/d^2,f^2,Comm(d,f),t^4,x^2,y^2,Comm(y,t),Comm(y,x),Comm(y,d),Comm(y,f),Comm(f,t),Comm(f,x),d^t*d/f,d^x*d,Comm(x,t)/d];
 elif kind=3 or kind=4 then
   Append(r,[t^4,x^2,y^2,d^4,h^x*h,f^t*f,Comm(d,t)/f,Comm(d,x)/h,Comm(x,t),Comm(x,y)]);
   if kind=4 then Add(r,h^2/f^2); fi;
 elif kind=5 or kind=6 or kind=7 then
   Append(r,[d^4,Comm(x,h),Comm(t,f),Comm(d,t)/f,Comm(x,d),Comm(x,y)/h,Comm(x,t)]);
   if kind=5 then Append(r,[x^4,y^4,t^4]);
   elif kind=6 then Append(r,[x^4/h^2,y^4/h^2,t^8/h^2]);
   else Append(r,[x^4/h^2,y^4/h^2,t^8]); fi;
 else
   Append(r,[t^4,d^4,h^x*h,f^t*f,Comm(d,t)/f,Comm(x,d),Comm(x,t),Comm(y,x)/h,y^2/h,x^2]);
 fi;
 Q:=L/r; ep:=EpimorphismPGroup(Q,2,6); P:=Image(ep);
 g:=List(GeneratorsOfGroup(Q),z->Image(ep,z)); t:=g[1]; x:=g[2]; y:=g[3];
 D:=Subgroup(P,[g[4],g[5],g[6],x^2,y^2,t^4]);
 M:=ClosureGroup(D,[x,y]); N:=ClosureGroup(D,t);
 Check(IsNormal(P,M) and IsNormal(P,N) and Intersection(M,N)=D);
 Check(Index(P,D)=16 and Index(M,D)=4 and Index(N,D)=4 and not t^2 in D);
 H:=DerivedSubgroup(M); F:=DerivedSubgroup(N);
 Check(Size(H)=4 and Size(F)=4 and IsCyclic(H) and IsCyclic(F));
 R:=ClosureGroup(H,F); J:=Intersection(H,F);
 G:=List([x,y,x*y],u->ClosureGroup(N,u)); A:=List(G,DerivedSubgroup); C:=List([x,y,x*y],u->Comm(u,t));
 Check(ForAll(C,c->c^2 in R and ForAll(GeneratorsOfGroup(R),z->Comm(z,c)=One(P))));
 Check(C[1]*C[2]/C[3] in R);
 for i in [1..3] do
   Check(IsSubset(ClosureGroup(R,C[i]),A[i]) and IsSubset(A[i],F) and C[i] in A[i]);
 od;
 ids:="large";
 if Size(P)<=256 then ids:=IdGroup(P); fi;
 Print("control ",kind," n=",Size(P)," P=",ids," |J|=",Size(J)," class=",NilpotencyClassOfGroup(M)," G' orders=",List(A,Size)," exps=",List(A,Exponent)," G'^2 orders=",List(A,z->Size(Agemo(z,2,1))),"\n");
 if Size(J)>1 then
   Check(C[1]^2*C[2]^2/C[3]^2 in J);
   for i in [1..3] do
     Check((C[i]^2 in J)=(Agemo(A[i],2,1)=J));
     Check((Order(C[i])=8)=(Exponent(A[i])=8));
   od;
   if Length(Set(List(A,AbelianInvariants)))=1 then Check(ForAll(A,z->Agemo(z,2,1)=J)); fi;
 elif NilpotencyClassOfGroup(M)=3 then
   Check(IsAbelian(D) and IsAbelian(ClosureGroup(D,t^2)));
   B:=Centralizer(M,H);
   if IsAbelian(B) then
     Check(y in B and not x in B and Size(A[2])<=8 and Size(A[1])>=8 and Size(A[3])>=8);
     if Length(Set(List(A,Size)))=1 then
       Check(ForAll([1,3],i->A[i]=ClosureGroup(F,Agemo(H,2,1))));
       Check(t^2 in Centre(P));
       ys:=List([1..3],i->Centralizer(G[i],A[i]));
       Check(IsAbelian(ys[2]) and not IsAbelian(ys[1]));
       Print("  abelian centralizers: ",List(ys,IsAbelian),"\n");
     fi;
   fi;
 else
   Check(IsAbelian(D) and IsSubset(Centre(P),R));
   T:=ClosureGroup(M,t^2);
   Check(NilpotencyClassOfGroup(T)<=2 and IsSubset(R,DerivedSubgroup(T)));
   Check(Exponent(CommutatorSubgroup(D,T))<=2);
   Check(ForAll(Difference(Elements(M),Elements(D)),z->Order(z)>=4));
   Check(C[1]^4*C[2]^4=C[3]^4);
   if Length(Set(List(A,Exponent)))=1 then
     Check(ForAll([x,y,x*y],u->Comm(u,t^2)^2=One(P)));
     cf:=Agemo(D,2,2); k:=Number(Elements(D),a->a^4=One(P));
     for u in [x,y,x*y] do
       Check((t^2*u)^4=t^8*u^4);
       for w in [u,t^2*u] do
         Check(ForAll(Elements(D),z->(w*z)^4=w^4*z^4));
         Check(Number(Elements(RightCoset(D,w)),z->z^4=One(P))=k*Number([w],z->z^4 in cf));
       od;
     od;
     Print("  |M^4:D^4|,|N^4:D^4|=",List([M,N],U->Index(Agemo(U,2,2),cf))," fourth counts M,N,G=",List(Concatenation([M,N],G),U->Number(Elements(U),z->z^4=One(P))),"\n");
   fi;
 fi;
end;;
for i in [1..9] do BuildControl(i); od;
QUIT;
