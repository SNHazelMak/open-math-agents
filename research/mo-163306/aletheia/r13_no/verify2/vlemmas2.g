SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Verifier (review_2) screen of the witness-free identities used in draft_2 §1 (Lemma 1 and display (1)),
# on every Case-2 configuration (P,N,M), M ~ N, P/N ~ C2^2, P/M ~ C4, |P:M cap N| = 16.
#  t1  D' <= J, [F,M] <= J, [H,N] <= J
#  t2  KH = H [F,t] Phi(F)                         (KH/H = Delta^2 U + 2 Delta U)
#  t3  X = H [M,t]  and  HF = H [D,t]              (X/H = Delta Y_M, X_0/H = Delta U)
#  t4  X = HF * prod_v C_v                         (X/F = Q + sum eta_v Y)
#  t5  C_v = F [N,g_v]                             (C_v/F = eta_v Y)
#  t6  R(G_v) = [C_v,N] Phi(C_v)   (exterior involution present)
#  t7  (Z = D/F elementary, exp(N/F)=4)  E_0(N) = <D,t^2>, E_0(G_v) = <D,t^2,g_v> (g_v exterior involution)
#  t8  (Z elementary) K <= R(G_v) <= F and R(G_v) = K [C_v,N] <c^2 : c in C_v>   (display (1))
Rfun:=function(G) local d; d:=DerivedSubgroup(G);
  return ClosureGroup(CommutatorSubgroup(d,G),FrattiniSubgroup(d)); end;;
E0:=function(G) local d,hom,A; d:=DerivedSubgroup(G);
  hom:=NaturalHomomorphismByNormalSubgroup(G,d); A:=Image(hom);
  return PreImage(hom,Omega(A,2,1)); end;;
fails:=[];; cnt:=rec(conf:=0,t1:=0,t2:=0,t3:=0,t4:=0,t5:=0,t6:=0,t7:=0,t8:=0);;
Fail:=function(tag,P) Add(fails,[tag,IdGroup(P)]); Print("FAIL ",tag," ",IdGroup(P),"\n"); end;;
TestConf:=function(P)
  local ab,ms,M,N,D,H,F,J,X,K,t,hom,G,C,g,inv,s1,s2,mx,x,idN,Gs,prodC,elemZ,RG,sq,Y;
  ab:=AbelianInvariants(P);
  if IsAbelian(P) or Length(ab)<3 or Maximum(ab)<4 then return; fi;
  ms:=List(GQuotients(P,CyclicGroup(4)),Kernel);
  mx:=MaximalSubgroups(P);
  for N in Set(List(Combinations(mx,2),y->Intersection(y[1],y[2]))) do
    if not IsNormal(P,N) or Size(P)/Size(N)<>4 then continue; fi;
    idN:=IdGroup(N);
    for M in ms do
      if Size(Intersection(M,N))*16<>Size(P) then continue; fi;
      if IdGroup(M)<>idN then continue; fi;
      cnt.conf:=cnt.conf+1;
      D:=Intersection(M,N); H:=DerivedSubgroup(M); F:=DerivedSubgroup(N); J:=Intersection(H,F);
      X:=DerivedSubgroup(P);
      if not (IsSubgroup(J,DerivedSubgroup(D)) and IsSubgroup(J,CommutatorSubgroup(F,M))
              and IsSubgroup(J,CommutatorSubgroup(H,N))) then Fail("t1",P); else cnt.t1:=cnt.t1+1; fi;
      t:=First(AsList(N),y->not y^2 in D);
      K:=Rfun(N);
      s1:=ClosureGroup(H,Concatenation(List(GeneratorsOfGroup(F),f->Comm(f,t)),
                                        GeneratorsOfGroup(FrattiniSubgroup(F))));
      if s1<>ClosureGroup(H,K) then Fail("t2",P); else cnt.t2:=cnt.t2+1; fi;
      if ClosureGroup(H,List(GeneratorsOfGroup(M),y->Comm(y,t)))<>X or
         ClosureGroup(H,List(GeneratorsOfGroup(D),y->Comm(y,t)))<>ClosureGroup(H,F) then
         Fail("t3",P); else cnt.t3:=cnt.t3+1; fi;
      hom:=NaturalHomomorphismByNormalSubgroup(P,N);
      Gs:=List(Filtered(AllSubgroups(Image(hom)),y->Size(y)=2),y->PreImage(hom,y));
      prodC:=ClosureGroup(ClosureGroup(H,F),Concatenation(List(Gs,y->GeneratorsOfGroup(DerivedSubgroup(y)))));
      if prodC<>X then Fail("t4",P); else cnt.t4:=cnt.t4+1; fi;
      Y:=N/F;
      elemZ:=IsElementaryAbelian(D/F) and Exponent(Y)=4;
      for G in Gs do
        C:=DerivedSubgroup(G);
        g:=First(GeneratorsOfGroup(G),y->not y in N);
        s2:=ClosureGroup(F,List(GeneratorsOfGroup(N),y->Comm(y,g)));
        if s2<>C then Fail("t5",P); else cnt.t5:=cnt.t5+1; fi;
        inv:=First(AsList(G),y->Order(y)=2 and not y in N);
        RG:=Rfun(G);
        if inv<>fail then
          if RG<>ClosureGroup(CommutatorSubgroup(C,N),FrattiniSubgroup(C)) then
            Fail("t6",P); else cnt.t6:=cnt.t6+1; fi;
        fi;
        if elemZ then
          if inv<>fail then
            if E0(N)<>ClosureGroup(D,t^2) or E0(G)<>ClosureGroup(D,[t^2,inv]) then
              Fail("t7",P); else cnt.t7:=cnt.t7+1; fi;
          fi;
          sq:=ClosureGroup(K,Concatenation(GeneratorsOfGroup(CommutatorSubgroup(C,N)),List(AsList(C),c->c^2)));
          if not (IsSubgroup(RG,K) and IsSubgroup(F,RG) and RG=sq) then Fail("t8",P); else cnt.t8:=cnt.t8+1; fi;
        fi;
      od;
    od;
  od;
end;;
start:=Runtime();;
for n in [32,64,128] do
  for i in [1..NrSmallGroups(n)] do TestConf(SmallGroup(n,i)); od;
  Print("order ",n," done ",cnt," fails=",Length(fails)," ms=",Runtime()-start,"\n");
od;
i:=0;;
while i<NrSmallGroups(256) and Runtime()-start<420000 do
  i:=i+1; TestConf(SmallGroup(256,i));
od;
Print("order 256 partial through id ",i," ",cnt," fails=",Length(fails)," ms=",Runtime()-start,"\n");
Print("DONE vlemmas2\n");
QUIT;
