SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Verifier screen of the general (witness-free) identities of draft_1 Lemma 1 on every
# Case-2 configuration (P,N,M) with M ~ N, P/N ~ C2^2, P/M ~ C4, MN = P.
Rfun:=function(G) local d; d:=DerivedSubgroup(G);
  return ClosureGroup(CommutatorSubgroup(d,G),FrattiniSubgroup(d)); end;;
fails:=[];; cnt:=rec(conf:=0,t1:=0,t2:=0,t3:=0,t4:=0,t5:=0,t6:=0,inv:=0);;
Fail:=function(tag,P) Add(fails,[tag,IdGroup(P)]); Print("FAIL ",tag," ",IdGroup(P),"\n"); end;;
TestConf:=function(P)
  local ab,c4,ns,ms,M,N,D,H,F,J,X,K,KM,t,hom,Vs,G,C,x,g,inv,B,s1,s2,mx,n,idN,idM,pairs;
  ab:=AbelianInvariants(P);
  if IsAbelian(P) or Length(ab)<3 or Maximum(ab)<4 then return; fi;
  ms:=List(GQuotients(P,CyclicGroup(4)),Kernel);
  mx:=MaximalSubgroups(P);
  ns:=[];
  for x in Combinations(mx,2) do AddSet(ns,Intersection(x[1],x[2])); od;
  for N in ns do
    if not IsNormal(P,N) or Size(P)/Size(N)<>4 then continue; fi;
    idN:=IdGroup(N);
    for M in ms do
      if Size(Intersection(M,N))*16<>Size(P) then continue; fi;
      if IdGroup(M)<>idN then continue; fi;
      cnt.conf:=cnt.conf+1;
      D:=Intersection(M,N); H:=DerivedSubgroup(M); F:=DerivedSubgroup(N); J:=Intersection(H,F);
      # t1: D'<=J, [F,M]<=J, [H,N]<=J
      if not (IsSubgroup(J,DerivedSubgroup(D)) and IsSubgroup(J,CommutatorSubgroup(F,M))
              and IsSubgroup(J,CommutatorSubgroup(H,N))) then Fail("t1",P); else cnt.t1:=cnt.t1+1; fi;
      t:=First(GeneratorsOfGroup(N),y->not y^2 in D);
      if t=fail then t:=First(AsList(N),y->not y^2 in D); fi;
      # t2: KH = H [F,t] Phi(F)
      K:=Rfun(N); KM:=Rfun(M);
      s1:=ClosureGroup(H,Concatenation(List(GeneratorsOfGroup(F),f->Comm(f,t)),
                                        GeneratorsOfGroup(FrattiniSubgroup(F))));
      if s1<>ClosureGroup(H,K) then Fail("t2",P); else cnt.t2:=cnt.t2+1; fi;
      # t3: |K|=|K_M|>1 is required only for witnesses; record |K|=|KM| (automatic)
      if Size(K)<>Size(KM) then Fail("t3",P); else cnt.t3:=cnt.t3+1; fi;
      # t4: [Phi(N),N] <= K (pairing on W well defined)
      if not IsSubgroup(K,CommutatorSubgroup(FrattiniSubgroup(N),N)) then Fail("t4",P); else cnt.t4:=cnt.t4+1; fi;
      hom:=NaturalHomomorphismByNormalSubgroup(P,N);
      for B in Filtered(AllSubgroups(Image(hom)),y->Size(y)=2) do
        G:=PreImage(hom,B); C:=DerivedSubgroup(G);
        g:=First(GeneratorsOfGroup(G),y->not y in N);
        # t5: C_v = F [N,g]
        s2:=ClosureGroup(F,List(GeneratorsOfGroup(N),y->Comm(y,g)));
        if s2<>C then Fail("t5",P); else cnt.t5:=cnt.t5+1; fi;
        # t6: R(G_v) = [C_v,N] Phi(C_v) when an involution exists in G_v \ N
        inv:=First(AsList(G),y->Order(y)=2 and not y in N);
        if inv<>fail then
          cnt.inv:=cnt.inv+1;
          if Rfun(G)<>ClosureGroup(CommutatorSubgroup(C,N),FrattiniSubgroup(C)) then
            Fail("t6",P); else cnt.t6:=cnt.t6+1; fi;
        fi;
      od;
    od;
  od;
end;;
start:=Runtime();;
for n in [16,32,64,128] do
  for i in [1..NrSmallGroups(n)] do TestConf(SmallGroup(n,i)); od;
  Print("order ",n," done ",cnt," fails=",Length(fails)," ms=",Runtime()-start,"\n");
od;
# order 256: sweep until time budget
i:=0;;
while i<NrSmallGroups(256) and Runtime()-start<300000 do
  i:=i+1; TestConf(SmallGroup(256,i));
od;
Print("order 256 done through id ",i," ",cnt," fails=",Length(fails)," ms=",Runtime()-start,"\n");
Print("DONE vlemmas\n");
QUIT;
