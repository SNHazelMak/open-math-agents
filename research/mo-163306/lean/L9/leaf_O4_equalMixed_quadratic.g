SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
em9Quad:=function(G,n)
 local l,m,wt,X,H,C,E,U,S,A,K,Q,V,R,T,D;
 l:=Filtered(AllSubgroups(G),g->IsSubgroup(g,Centre(G)));
 wt:=x->Size(x)*Size(Centralizer(G,x));
 m:=Maximum(List(l,wt)); l:=Filtered(l,x->wt(x)=m);
 for X in l do
   if not IsNormal(G,X) then continue;fi;
   C:=Centralizer(G,X);
   if not IsAbelian(C) then continue;fi;
   for S in l do
     if X=S or not IsSubgroup(S,X) then continue;fi;
     U:=Centralizer(G,S);
     if not IsSubgroup(U,CommutatorSubgroup(C,S)) then continue;fi;
     A:=S/X; V:=C/U;
     Assert(0,IsAbelian(A) and Size(A)=Size(V));
     K:=ClosureGroup(X,Subgroup(G,List(AsList(S),x->x^2)));
     Q:=Subgroup(G,Filtered(AsList(S),x->x^2 in X));
     Assert(0,K in l and Q in l);
     Assert(0,AbelianInvariants(A)=AbelianInvariants(V));
     n[1]:=n[1]+1;
     if K<>X then n[2]:=n[2]+1;fi;
     if not IsElementaryAbelian(A) or Size(A)<4 then continue;fi;
     n[3]:=n[3]+1;
   od;
 od;
end;;
em9counts:=[0,0,0];;
for em9n in [8,16,32,64] do
 for em9i in [1..NrSmallGroups(em9n)] do
   em9g:=SmallGroup(em9n,em9i);
   if not IsAbelian(em9g) then em9Quad(em9g,em9counts);fi;
 od;
 Print("through ",em9n,": ",em9counts,"\n");
od;
QUIT;
