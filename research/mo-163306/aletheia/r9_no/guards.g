SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
started9:=Runtime();;
Guards9:=function()
 local P,g,t,x,y,M,N,D,Q,C,S,j,w,r,H;
 P:=AbelianGroup(IsPcGroup,[4,4,4]); g:=IndependentGeneratorsOfAbelianGroup(P);
 t:=g[1]; x:=g[2]; y:=g[3]; M:=Group(x,y); D:=Group(x^2,y^2); N:=ClosureGroup(D,t);
 Assert(0,Intersection(M,N)=D and Omega(M,2,1)=D and Omega(P,2,1)=Omega(N,2,1) and Omega(P,2,1)<>D);
 Print("no-exterior guard control ",IdGroup(P)," Omega sizes ",List([D,M,N,P],z->Size(Omega(z,2,1))),"\n");
 P:=AbelianGroup(IsPcGroup,[8,2,2]); g:=ShallowCopy(IndependentGeneratorsOfAbelianGroup(P));
 SortBy(g,a->-Order(a)); t:=g[1]; x:=g[2]; y:=g[3]; N:=Group(t); M:=Group(t^2*x,y); D:=Group(t^4);
 Assert(0,Intersection(M,N)=D and Omega(N,2,1)=D and not IsSubgroup(D,Omega(M,2,1)));
 Assert(0,IsTrivial(FrattiniSubgroup(D)) and not IsTrivial(FrattiniSubgroup(M)));
 Print("mixed-lift guard control ",IdGroup(P)," Phi sizes ",List([D,M],z->Size(FrattiniSubgroup(z))),"\n");
 Q:=QuaternionGroup(IsPcGroup,8); C:=CyclicGroup(IsPcGroup,8); S:=DirectProduct(Q,C);
 t:=Image(Embedding(S,2),MinimalGeneratingSet(C)[1]);
 g:=List(MinimalGeneratingSet(Q),a->Image(Embedding(S,1),a)); x:=g[1]; y:=g[2];
 j:=NaturalHomomorphismByNormalSubgroup(S,Group(t^4*x^2));
 x:=Image(j,x); y:=Image(j,y); t:=Image(j,t); P:=Image(j);
 M:=Group(x,y); N:=Group(t); D:=Intersection(M,N); H:=DerivedSubgroup(P);
 Assert(0,Omega(M,2,1)=D and Omega(N,2,1)=D and ForAll([x,y,x*y],a->Order(a*t^2)=2));
 Assert(0,t^4 in H and t^4 in FrattiniSubgroup(M) and not t^4 in FrattiniSubgroup(D));
 Print("all-shift control ",IdGroup(P)," kernel IDs ",List([M,N],IdGroup),"\n");
end;;
Guards9();
Ranks9:=function()
 local A,C,x,y,T,aut,L,i,n,j,k,V,E,Z,ds,B,F,H,s;
 n:=0; s:=[0,0,0];
 for A in [ElementaryAbelianGroup(IsPcGroup,8),AbelianGroup(IsPcGroup,[4,2])] do
   n:=n+1;
   for aut in Elements(AutomorphismGroup(A)) do
     if Runtime()-started9>35000 then Error("CPU cap in cyclic operators"); fi;
     if not Order(aut) in [1,2,4] then continue; fi;
     B:=Group(List(GeneratorsOfGroup(A),a->a^-1*Image(aut,a)));
     if Size(B)<>4 or not IsElementaryAbelian(B) then continue; fi;
     F:=Group(List(GeneratorsOfGroup(B),a->a^-1*Image(aut,a)));
     Assert(0,Size(F)=2);
     for x in Filtered(Elements(B),a->not IsOne(a) and Image(aut,a)=a) do
       Assert(0,x in F);
       s[n]:=s[n]+1;
     od;
   od;
 od;
 for i in [1..NrSmallGroups(16)] do
   if Runtime()-started9>35000 then Error("CPU cap in intrinsic subgroups"); fi;
   H:=SmallGroup(16,i);
   n:=n+1;
   if RankPGroup(H)<3 then continue; fi;
   for j in NormalSubgroups(H) do
     if Size(j)<>4 or not IsElementaryAbelian(H/j) then continue; fi;
     Assert(0,Size(FrattiniSubgroup(H))<=2);
     for k in NormalSubgroups(H) do
       if Size(k)=2 and IsSubgroup(j,k) and not IsSubgroup(k,FrattiniSubgroup(H)) then
         Assert(0,ClosureGroup(k,FrattiniSubgroup(H))=j and IsElementaryAbelian(j));
         s[3]:=s[3]+1;
       fi;
     od;
   od;
 od;
 Print("IDs visited ",n-2," plus two abelian models; fixed-line tests and distinct-line joins ",s,"\n");
end;;
Ranks9();
Print("CPU ms ",Runtime()-started9," guards complete\n");
QUIT;
