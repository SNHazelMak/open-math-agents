# GAP 4.16.1; run from research/mo-163306.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c4/test1/lib.g");;
PLCom:=CommutatorSubgroup;;
PLPhi:=FrattiniSubgroup;;
PL3:=X->PLCom(DerivedSubgroup(X),X);;
PLJJ:={X,J}->PLCom(PLCom(X,J),J);;
PLJ:={J,X}->PLCom(PLCom(J,X),X);;
PLOmega:=X->Subgroup(X,Filtered(AsList(X),x->Order(x)=2));;

# Test the Frattini comparison with arbitrary abelian normal supplements,
# and the central-mod-involutions reduction with arbitrary normal subgroups.
PLSmall:=function()
 local n,i,P,X,N,M,D,A,v,rows,f,B,C,m,n1,s,st,h,J,Y,E,Z,Q,H,L,b,K;
 st:=[0,0,0,0,0,0,0];
 for n in [16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   P:=SmallGroup(n,i);
   if IsAbelian(P) then continue;fi;
   Z:=Soc2(P);
   H:=Filtered(AsList(P),x->Order(x)=2 and ForAll(GeneratorsOfGroup(P),g->Comm(x,g) in Z));
   for h in H do
    Assert(0,h in Centralizer(P,PLPhi(P)));
    if h in Z then continue;fi;
    for J in Filtered(NormalSubgroups(P),A->Index(P,A) in [4,8] and not h in A) do
     L:=ClosureGroup(J,h);
     for b in GeneratorsOfGroup(P) do
      E:=ClosureGroup(L,b);
      if E=L then continue;fi;
      st[1]:=st[1]+1;
      Assert(0,IsSubgroup(PLJ(J,P),PL3(E)));
      if Size(PL3(E))>1 then st[2]:=st[2]+1;fi;
     od;
    od;
   od;
   rows:=EvTriples(P)[2];
   for M in EvKernelsToC4(P) do
    for v in rows do
     N:=v[1];
     if ClosureGroup(M,N)<>P or IdGroup(M)<>IdGroup(N) then continue;fi;
     st[3]:=st[3]+1;D:=Intersection(M,N);A:=PLPhi(D);
     f:=IsomorphismGroups(M,N);
     for B in NormalSubgroups(M) do
      if not IsAbelian(B) or ClosureGroup(B,D)<>M then continue;fi;
      C:=Image(f,B);
      if Index(C,Intersection(C,D))>2 then continue;fi;
      st[4]:=st[4]+1;
      m:=Intersection(PLPhi(M),B);n1:=Intersection(PLPhi(N),C);
      Assert(0,ClosureGroup(A,m)=PLPhi(M) and Size(m)=Size(n1));
      s:=Size(Intersection(A,C))/Size(Intersection(A,B));
      Assert(0,s>=2);
      if s=2 then
       st[5]:=st[5]+1;
       Assert(0,Intersection(PLPhi(N),D)=ClosureGroup(A,n1));
      fi;
     od;
    od;
   od;
   for B in NormalSubgroups(P) do
    if not IsAbelian(B) then continue;fi;
    Q:=Centralizer(P,B);
    for b in RightTransversal(P,Q) do
     Y:=PLCom(B,Group(b));K:=PLCom(Y,Group(b));
     if Size(K)>1 then continue;fi;
     st[6]:=st[6]+1;
     Assert(0,PLJJ(ClosureGroup(Q,b),B)=TrivialSubgroup(P));
     if Size(Y)>1 then st[7]:=st[7]+1;fi;
    od;
   od;
  od;
 od;
 Print("small [cyclic, nontrivial, markings, supplements, sharp, action, moved] ",st,"\n");
end;;

# A 4-dimensional elementary module: the two commuting differences form
# a hyperbolic pair. Coordinate order b,p,i,y; add an independent b0.
PLMixed:=function()
 local X,perm,T,B,b0,b,l,h,J,N,lines,base,vals,Y,r;
 X:=Tuples([0,1],5);
 perm:=f->PermList(List(X,x->Position(X,List(f(x),a->a mod 2))));
 T:=List(IdentityMat(5),v->perm(x->x+v));B:=Group(T);b:=T[1];b0:=T[5];
 l:=perm(x->[x[1],x[2],x[3]+x[1],x[4]+x[2],x[5]]);
 h:=perm(x->[x[1],x[2]+x[1],x[3],x[4]+x[3],x[5]]);
 J:=Group(T[2],T[3],T[4],l);N:=ClosureGroup(J,h);Y:=Group(T[4]);
 Assert(0,Comm(l,h)=() and PLCom(PLCom(B,Group(l)),Group(h))=Y);
 r:=ClosureGroup(B,Group(l,h));
 Assert(0,Centralizer(r,PLCom(B,r))=B);
 lines:=List([b,b0,b*b0],a->ClosureGroup(N,a));
 vals:=List(lines,G->Size(PLJ(J,G)));
 Assert(0,vals=[2,1,2] and ForAll(lines,G->Size(PLJJ(G,J))=1));
 Print("mixed [order, JRR] ",[Size(r),vals],"\n");
end;;

# B=C8 x C2; a central even involution h in N modulo elementary centre.
# The shift by 3 has square difference 4. In a second control use an
# involution in the exterior coset, not the original lift, to detect it.
PLSquare:=function()
 local X,perm,b,b0,h,B,T,N,G,lines,Y,a,vals,j,om;
 X:=Cartesian([0..7],[0,1]);
 perm:=f->PermList(List(X,x->Position(X,f(x[1],x[2]))));
 b:=perm({i,j}->[(i+1) mod 8,j]);b0:=perm({i,j}->[i,1-j]);
 h:=perm({i,j}->[(3*i) mod 8,j]);B:=Group(b,b0);T:=Group(b^2);
 N:=Group(b^2,h);G:=ClosureGroup(B,h);Y:=Group(b^4);
 lines:=List([b,b0,b*b0],a->ClosureGroup(N,a));
 vals:=List(lines,L->Size(PLJJ(L,N)));
 Assert(0,vals=[2,1,2] and PLCom(PLCom(B,Group(h)),Group(h))=Y);
 Print("diagonal [order, GJJ] ",[Size(G),vals],"\n");
 # In the dihedral version the chosen lift b has order eight,
 # but b times the inversion is an involution.
 h:=perm({i,j}->[(-i) mod 8,j]);N:=Group(b^2,h);G:=ClosureGroup(B,h);
 lines:=List([b,b0,b*b0],a->ClosureGroup(N,a));
 vals:=List(lines,L->Size(PL3(PLOmega(L))));
 Assert(0,vals=[2,1,2] and Comm(Comm(b*h,h),h)=b^4);
 Print("involutions [order, third terms] ",[Size(G),vals],"\n");
end;;

PLMixed();
PLSquare();
PLSmall();
QUIT;
