SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Test8:=function(ok,label) if not ok then Error(label); fi; end;;
CS8:=CommutatorSubgroup;;
Power8:=function(H,n) return Subgroup(H,List(Elements(H),u->u^n)); end;;
Rad8:=function(H)
  local gs,els;
  gs:=GeneratorsOfGroup(H);
  els:=Filtered(Elements(H),a->ForAll(gs,b->Order(Comm(a,b))<=2));
  Test8(Size(Group(els))=Length(els),"radical");
  return Group(els);
end;;
Mark8:=function(i)
  local L,a,t,x,y,d,k,h,f,e,b,c,rels,I,j,l,z,z0,comm,extra,Q,ep,P,D,M,N,H,F,J,R,E,B,X,Z,C,W,EB,
        U,A,G,S,v,r,s,K,u,w,p,hard,mixed,controls,V,T,D0,LM,LN,LG,act,m,n,g,roots,sizes,counts,ev;
  L:=FreeGroup(10); a:=GeneratorsOfGroup(L);
  t:=a[1]; x:=a[2]; y:=a[3]; d:=a[4]; k:=a[5]; h:=a[6]; f:=a[7]; e:=a[8]; b:=a[9]; c:=a[10];
  hard:=i>=9; mixed:=i>=5;
  rels:=[t^4,x^4,y^4,d^4,k^2,h^4,f^4,e^2,b^2,c^4];
  comm:=List([1..10],j->List([1..10],l->One(L)));
  comm[4][1]:=f; comm[5][1]:=b;
  if i in [1,5] then Add(rels,b/e);
  elif i in [2,6] then Add(rels,e/f^2);
  elif i in [3,7] then Append(rels,[e/f^2,b/h^2]);
  else Add(rels,b/h^2); fi;
  if mixed then
    comm[4][2]:=h; comm[4][3]:=e;
    comm[6][2]:=h^2; comm[7][1]:=f^2;
    Append(rels,[x^2,y^2]);
  else
    comm[3][2]:=h; comm[4][2]:=e;
  fi;
  if not hard then Add(rels,c);
  else
    Add(rels,c^2/h^2);
    comm[3][1]:=c; comm[10][3]:=h^2;
    if i=9 then comm[2][1]:=e;
    else
      comm[10][4]:=h^2; comm[8][1]:=h^2;
      comm[3][2]:=h; comm[6][3]:=h^2; comm[6][4]:=h^2;
    fi;
  fi;
  for j in [2..10] do for l in [1..j-1] do Add(rels,Comm(a[j],a[l])/comm[j][l]); od;od;
  Q:=L/rels; ep:=EpimorphismPGroup(Q,2,5); P:=Image(ep);
  a:=List(GeneratorsOfGroup(Q),z->Image(ep,z));
  t:=a[1]; x:=a[2]; y:=a[3]; d:=a[4]; k:=a[5]; h:=a[6]; f:=a[7]; e:=a[8]; b:=a[9]; c:=a[10];
  D:=Subgroup(P,Concatenation(a{[4..10]},[x^2,y^2,t^4]));
  M:=ClosureGroup(D,[x,y]); N:=ClosureGroup(D,t);
  Test8(Index(P,D)=16 and Index(P,M)=4 and Index(P,N)=4 and IsNormal(P,M) and IsNormal(P,N) and not t^2 in D and Intersection(M,N)=D,"marking");
  X:=DerivedSubgroup(P); H:=DerivedSubgroup(M); F:=DerivedSubgroup(N); J:=Intersection(H,F); R:=ClosureGroup(H,F);
  Z:=FrattiniSubgroup(H); C:=FrattiniSubgroup(F); W:=ClosureGroup(Z,C);
  E:=Omega(H,2); B:=Omega(F,2); EB:=ClosureGroup(E,B);
  Test8(ForAll([H,F],z->AbelianInvariants(z)=[2,4]) and Z<>C and Size(J)>1,"shapes");
  Test8(IsAbelian(R) and IsSubset(EB,CS8(R,P)) and IsSubset(Centre(M),E) and IsSubset(Centre(N),B),"actions");
  V:=[x,y,x*y]; G:=List(V,u->ClosureGroup(N,u)); A:=List(G,DerivedSubgroup);
  S:=List(A,FrattiniSubgroup); U:=List([1..3],j->CS8(A[j],G[j]));
  Test8(ForAll(V,u->Comm(u,t)^2 in R and Comm(u,t^2) in EB),"s commutators");
  Print("control ",i," |P|=",Size(P)," J=H^2/F^2/W ",[J=Z,J=C,J=W],
        " |A|=",List(A,Size)," |S|=",List(S,Size)," |U|=",List(U,Size));
  s:=t^2; K:=ClosureGroup(M,s);
  if not mixed then
    Test8(IsSubset(E,CS8(D,M)) and IsTrivial(CS8(H,D)),"unmixed");
    Test8(ForAny(V,u->ForAll(Elements(D),z->Order(u*z)>2 and Order(s*u*z)>2)),"even obstruction");
  else
    Test8(IsSubset(E,CS8(D,Group(y))) and not IsSubset(E,CS8(D,Group(x))),"mixed");
    if J<>Z then Test8(Length(Set(List(A,Size)))>1 or Length(Set(List(U,Size)))>1 or ForAll(S,z->z=W),"mixed split");fi;
  fi;
  for u in V do
    Test8(ForAll(Elements(D),z->(u*z)^4=u^4*z^4*Comm(z,u)^2 and (s*u*z)^4=s^4*(u*z)^4 and (u*z)^8=u^8*z^8),"fourth powers");
  od;
  if hard then
    Test8(ForAll(S,z->z=W) and ForAll(A,IsAbelian) and IsTrivial(CS8(X,R)),"hard square branch");
    D0:=Intersection(D,Rad8(N)); LM:=Rad8(M); LN:=Rad8(N); LG:=List(G,Rad8);
    Test8(Intersection(LM,D)=D0 and ClosureGroup(D0,s)=LN and ForAll(LG,z->z=LN) and IsSubset(D0,X),"common radical");
    Test8(Comm(Comm(y,t),y)=h^2 and Comm(y^2,t)=One(P),"nonzero q");
    Print(" |rad M',rad N'|=",List([LM,LN],z->Size(DerivedSubgroup(z))));
    if i=10 then
      Test8(IsAbelian(LM) and IsAbelian(LN) and IsAbelian(D0) and CS8(D0,Group(d))=J,"last branch");
      Test8(ForAll(G,z->CS8(LN,z)=B) and CS8(D0,M)=J and IsTrivial(CS8(F,D)),"last action");
      Test8(Comm(e,t)=h^2 and Comm(e,d)=One(P) and Comm(c,d)=h^2,"two characters");
      sizes:=List([M/Z,N/C],z->Index(z,Centre(z)));
      Test8(sizes[1]<=8 and sizes[2]>=16,"center indices");
      Print(" center indices=",sizes);
    fi;
  fi;
  Print("\n");
end;;
for i8 in [1..10] do Mark8(i8);od;
Print("all controls complete\n");
QUIT;
