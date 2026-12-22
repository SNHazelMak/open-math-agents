Read("../../evolve/evaluate.g");;
Read("twist.g");;
PhiCheck9:=function(p)
  local P,M,N,D,x,y,z,F,E,K,km,kn;
  P:=p[1]; M:=p[2]; N:=p[3]; D:=p[4];
  x:=First(MinimalGeneratingSet(M),r->not r in D);
  y:=First(MinimalGeneratingSet(M),r->not r in ClosureGroup(D,x));
  z:=First(MinimalGeneratingSet(N),r->not r^2 in D);
  F:=FrattiniSubgroup(D);
  E:=ClosureGroup(ClosureGroup(F,CommutatorSubgroup(D,M)),[x^2,y^2,Comm(x,y)]);
  K:=ClosureGroup(F,CommutatorSubgroup(D,N));
  km:=DerivedSubgroup(E);
  kn:=ClosureGroup(DerivedSubgroup(K),List(GeneratorsOfGroup(K),r->Comm(r,z^2)));
  if E<>FrattiniSubgroup(M) or ClosureGroup(K,z^2)<>FrattiniSubgroup(N)
      or km<>DerivedSubgroup(FrattiniSubgroup(M)) or kn<>DerivedSubgroup(FrattiniSubgroup(N)) then Error("Phi formula"); fi;
  return [Size(km),Size(kn),List(LowerCentralSeries(N),Size)];
end;;
Small9:=function()
  local n,i,P,M,N,D,p,q,Ms,Ns,r,s,ct,Q,w,t,H,z,changed;
  ct:=[0,0,0,0]; changed:=[0,0];
  Q:=QuaternionGroup(IsPcGroup,8); w:=First(AsList(Q),x->Order(x)=2);
  H:=CyclicGroup(IsPcGroup,8); z:=First(AsList(H),x->Order(x)=2);
  for n in [16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-start9>cap9 then Print("LIMIT ",ct,"\n"); return; fi;
      P:=SmallGroup(n,i); ct[1]:=ct[1]+1;
      if RankPGroup(P)<3 then continue; fi;
      Ms:=EvKernelsToC4(P); if Ms=[] then continue; fi;
      Ns:=List(EvTriples(P)[2],a->a[1]);
      for M in Ms do
        for N in Ns do
          D:=Intersection(M,N);
          if Size(D)*16<>n then continue; fi;
          p:=[P,M,N,D]; ct[2]:=ct[2]+1;
          r:=PhiCheck9(p);
          if Size(D)=1 or ct[3]>=48 then continue; fi;
          q:=Twist9(p,Q,w,false); s:=PhiCheck9(q);
          if s<>r then Error("quaternion twist"); fi;
          if AbelianInvariants(M)<>AbelianInvariants(q[2]) then changed[1]:=changed[1]+1; fi;
          ct[3]:=ct[3]+1;
          q:=Twist9(p,H,z,true); s:=PhiCheck9(q);
          if s<>r then Error("cyclic twist"); fi;
          if AbelianInvariants(N)<>AbelianInvariants(q[3]) then changed[2]:=changed[2]+1; fi;
          ct[4]:=ct[4]+1;
        od;
      od;
    od;
  od;
  Print("SMALL ",ct," CHANGED ",changed," ",Runtime()-start9,"\n");
end;;
Linear9:=function()
  local n,G,V,h,b,c,t,A,a,d,X,I,ct,U,R,iso,u;
  ct:=[0,0,0,0,0];
  for n in [2,3,4] do
    G:=GL(n,2); V:=GF(2)^n; I:=One(G); ct[1]:=ct[1]+1;
    iso:=IsomorphismPermGroup(G);
    for h in AllHomomorphismClasses(AlternatingGroup(4),Image(iso)) do
      if Runtime()-start9>cap9 then Print("LIMIT ",ct,"\n"); return; fi;
      b:=PreImagesRepresentative(iso,Image(h,(1,2)(3,4))); t:=PreImagesRepresentative(iso,Image(h,(1,2,3))); c:=b^t;
      A:=Centralizer(Image(iso),Image(h)); ct[2]:=ct[2]+1;
      for u in A do
        if Order(u)>4 or Order(u)=3 then continue; fi;
        a:=PreImagesRepresentative(iso,u);
        if a^4<>I then continue; fi;
        X:=a-I; U:=Subspace(V,List(X^2));
        for d in U do
          if d*a<>d or d*t<>d or d*b<>d then continue; fi;
          ct[3]:=ct[3]+1;
          R:=RankMat(Concatenation(List(b*a^2-I),List(c-I),[d]));
          if R<>RankMat(X)+1 then continue; fi;
          ct[4]:=ct[4]+1;
          if RankMat(Concatenation(List(b-I),List(X)))=RankMat(X) or n-RankMat(X)<3 then Error("linear filter"); fi;
          if RankMat(X)>0 then ct[5]:=ct[5]+1; fi;
        od;
      od;
    od;
  od;
  Print("LINEAR ",ct," ",Runtime()-start9,"\n");
end;;
