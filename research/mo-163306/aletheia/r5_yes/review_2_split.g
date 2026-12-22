SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

RunSplits:=function()
  local H,V,a,c,U,A,G,P,D,K,N,F,M,j,b,T,W,X,r,R,inv,Ms,f,g,acts,h,i,y,s,id,
    total,checks,eligible,classes,normtab,counts,t,d,z,part,nc,e,good,RN,RM;
  H:=DirectProduct(CyclicGroup(4),AlternatingGroup(4));
  V:=SylowSubgroup(Image(Embedding(H,2)),2);
  a:=First(Image(Embedding(H,1)),u->Order(u)=4);
  c:=First(H,u->Order(u)=3);
  for s in [1,2,4,8,16] do
    total:=0; checks:=0; eligible:=0; classes:=0; counts:=[0,0];
    for id in [1..NrSmallGroups(s)] do
      U:=SmallGroup(s,id);
      if not IsAbelian(U) then continue; fi;
      A:=AutomorphismGroup(U); acts:=AllHomomorphismClasses(H,A);
      for h in acts do
        total:=total+1;
        G:=SemidirectProduct(H,h,U);
        D:=Image(Embedding(G,2)); f:=Embedding(G,1);
        W:=List(Filtered(V,u->Order(u)=2),u->Image(f,u));
        r:=Image(f,a)^2; t:=Image(f,c);
        K:=ClosureGroup(D,Group(Concatenation(W,[r])));
        N:=ClosureGroup(D,Group(Image(f,a)));
        P:=ClosureGroup(K,N);
        X:=ClosureGroup(D,Group(W));
        inv:=B->Number(B,u->u^2=One(P));
        if Size(P)<>16*s or Image(f,a)^t<>Image(f,a) or Set(W,u->u^t)<>Set(W)
          or W[1]^t=W[1] or inv(X)=inv(N) then Error("split fixed"); fi;
        Ms:=List([1..3],i->ClosureGroup(D,Group(W[i],W[(i mod 3)+1]*r)));
        if Length(Set(Ms))<>3 or Set(Ms,B->B^t)<>Set(Ms) or Ms[1]^t=Ms[1]
          or not ForAll(Ms,B->Intersection(B,N)=D and IsCyclic(P/B)) then Error("graphs"); fi;
        M:=Ms[1]; classes:=classes+3;
        RM:=First(NormalSubgroups(M),B->Index(M,B)=4 and IsAbelian(B) and IsCyclic(M/B));
        RN:=First(NormalSubgroups(N),B->Index(N,B)=4 and IsAbelian(B) and AbelianInvariants(N/B)=[2,2]);
        if RM<>fail and RN<>fail then
          eligible:=eligible+1;
          if Size(ClosureGroup(RM,D))=Size(M) then counts[1]:=counts[1]+1;
          else counts[2]:=counts[2]+1; fi;
          T:=CommutatorSubgroup(D,K);
          if not IsSubset(Centre(P),T) or Exponent(T)>2 or Size(CommutatorSubgroup(D,Group(r)))>2 then Error("centrality"); fi;
          for d in D do
            for y in W do
              z:=Comm(y*d,r);
              if Order(z)>2 or not z in Centre(K) or (y*d*r)^4<>(y*d)^4 then Error("commutator"); fi;
              checks:=checks+1;
            od;
          od;
          if inv(M)=inv(N) then Error("split moved failed involution count"); fi;
        fi;
      od;
    od;
    Print(Size(H)*s/3," [actions,moved graphs,both auxiliary subgroups,DF cases,commutators]=", [total,classes,eligible,counts,checks],"\n");
  od;
end;;
RunSplits();
Print("PASS\n");
QUIT;
