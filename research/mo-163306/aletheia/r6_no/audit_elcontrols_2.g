SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckC:=function(ok,label) if not ok then Error(label); fi;end;;
CentCount:=function(Y) local Z; Z:=Centre(Y);return Number(Elements(Y),g->g^2 in Z);end;;
ControlC:=function(i)
  local L,g,t,x,y,d,h,f,j,e,b,rel,comm,k,l,Q,ep,P,M,N,D,J,H,F,R,K,s,V,G,A,U,O,
       even,u,a,sc,ct,act,ker,v,r,cc,classes,W,WH,WF,gen;
  L:=FreeGroup(9); g:=GeneratorsOfGroup(L); t:=g[1]; x:=g[2]; y:=g[3]; d:=g[4]; h:=g[5]; f:=g[6]; j:=g[7]; e:=g[8]; b:=g[9];
  rel:=[t^4,x^4,y^4,d^4,h^2,f^2,j^2,e^2,b^2];
  comm:=List([1..9],k->List([1..9],l->One(L)));
  comm[4][1]:=f; comm[6][1]:=b;
  if i=1 then
    comm[4][2]:=h; comm[5][4]:=j; comm[3][2]:=e; Append(rel,[x^2,y^2]);
  elif i=2 then
    comm[3][2]:=h; comm[5][2]:=j; comm[5][3]:=e; comm[6][4]:=j;
  else
    comm[3][2]:=h; comm[5][2]:=e; comm[6][4]:=j; comm[4][3]:=j;
    if i=4 then comm[3][1]:=f;fi;
  fi;
  for k in [2..9] do for l in [1..k-1] do Add(rel,Comm(g[k],g[l])/comm[k][l]);od;od;
  Q:=L/rel;ep:=EpimorphismPGroup(Q,2,5);P:=Image(ep);
  g:=List(GeneratorsOfGroup(Q),z->Image(ep,z));
  t:=g[1];x:=g[2];y:=g[3];d:=g[4];h:=g[5];f:=g[6];j:=g[7];e:=g[8];b:=g[9];
  D:=Subgroup(P,Concatenation(g{[4..9]},[x^2,y^2])); M:=ClosureGroup(D,[x,y]); N:=ClosureGroup(D,t);
  H:=DerivedSubgroup(M); F:=DerivedSubgroup(N); J:=Intersection(H,F); R:=ClosureGroup(H,F);
  CheckC(Index(P,D)=16 and Index(P,M)=4 and Index(P,N)=4 and IsNormal(P,M) and IsNormal(P,N) and not t^2 in D and Intersection(M,N)=D,"marking");
  CheckC(Size(H)=8 and Size(F)=8 and Size(J)=2 and IsElementaryAbelian(R),"shapes");
  V:=[x,y,x*y];s:=t^2;K:=ClosureGroup(M,s);G:=List(V,u->ClosureGroup(N,u));A:=List(G,DerivedSubgroup);U:=List([1..3],k->CommutatorSubgroup(A[k],G[k]));
  CheckC(IsElementaryAbelian(DerivedSubgroup(K)) and NilpotencyClassOfGroup(K)<=3 and s^2 in Centre(P),"fourth powers");
  CheckC(ForAll(Elements(K),a->ForAll(GeneratorsOfGroup(K),u->(a*u)^4=a^4*u^4)),"power homomorphism");
  O:=List(G,Y->Number(Elements(Y),a->Order(a)=2 and not a in N));
  Print("control ",i," |P|=",Size(P)," |J|=",Size(J)," action orders=",List([M,N],Y->Index(Y,Centralizer(Y,DerivedSubgroup(Y))))," U=",List(U,Size)," involutions=",O);
  if i=1 then
    CheckC(CommutatorSubgroup(H,D)=J and IsTrivial(CommutatorSubgroup(F,D)),"active D");
    sc:=List(G,CentCount);
    ct:=List([One(P),s,x,s*x],u->Number(Elements(D),z->(u*z)^2 in Centre(G[1])));
    CheckC(sc[1]<=2*Size(D) and sc[2]>2*Size(D) and Sum(ct)=sc[1] and ForAll(ct,z->2*z<=Size(D)),"central square split");
    CheckC(ForAll(Elements(G[1]),a->not a in K or Comm((a*d)^2,d)=Comm(a^2,d)*Comm(Comm(d,a),d)),"coset pairing");
    Print(" central squares=",sc," even pieces=",ct," |D|=",Size(D));
  elif i=2 then
    CheckC(CommutatorSubgroup(H,M)=Group(j,e) and CommutatorSubgroup(F,N)=Group(j,b),"common kernels");
    CheckC(O[2]=0 and O[3]=0,"nonzero directions");
  else
    CheckC(CommutatorSubgroup(H,M)=Group(e) and O[1]=0 and O[3]=0,"transvection obstruction");
  fi;
  Print("\n");
end;;
for iC in [1..3] do ControlC(iC);od;
Print("controls complete\n");
QUIT;
