# Verifier screen for r11_no/draft_1.md: general identities behind Lemmas 1, 3, 6
# on all Case-2 markings (P,M,N) (P/M ~ C4, P/N ~ C2^2, |P:M cap N| = 16).
SizeScreen([3000,24]);;
LoadPackage("smallgrp");;
RR:=function(Y) local F; F:=DerivedSubgroup(Y);
  return ClosureGroup(FrattiniSubgroup(F),CommutatorSubgroup(F,Y)); end;;
E0:=function(Y) local F; F:=DerivedSubgroup(Y);
  return Subgroup(Y,Filtered(Elements(Y),z->z^2 in F)); end;;
Markings:=function(P)
  local X,hom,A,subs,Ns,Ms,res,N,M;
  X:=DerivedSubgroup(P); hom:=NaturalHomomorphismByNormalSubgroup(P,X);
  A:=Image(hom); subs:=AllSubgroups(A);
  Ns:=List(Filtered(subs,s->IsElementaryAbelian(A/s) and Index(A,s)=4),s->PreImage(hom,s));
  Ms:=List(Filtered(subs,s->Index(A,s)=4 and IsCyclic(A/s)),s->PreImage(hom,s));
  res:=[];
  for N in Ns do for M in Ms do
    if Index(P,Intersection(M,N))=16 then Add(res,[M,N]); fi;
  od; od;
  return res;
end;;
Screen:=function(n,ids,cap)
  local start,ct,i,P,mk,M,N,D,F,H,J,K,t,Q,iv,V,g,G,C,v,L,x,Y,fail1;
  start:=Runtime(); ct:=List([1..8],i->0);
  for i in ids do
    if Runtime()-start>cap then Print("  cap reached before id ",i,"\n"); break; fi;
    P:=SmallGroup(n,i);
    if Rank(P)<3 or Maximum(Concatenation([1],AbelianInvariants(P)))<4 then continue; fi;
    ct[1]:=ct[1]+1;
    iv:=Filtered(Elements(P),z->Order(z)=2);
    for mk in Markings(P) do
      M:=mk[1]; N:=mk[2]; D:=Intersection(M,N); F:=DerivedSubgroup(N); H:=DerivedSubgroup(M);
      J:=Intersection(H,F); K:=RR(N); ct[2]:=ct[2]+1;
      t:=First(GeneratorsOfGroup(N),z->not z^2 in D);
      if t=fail then t:=First(Elements(N),z->not z^2 in D); fi;
      # identities of section 1
      if not IsSubgroup(J,DerivedSubgroup(D)) or not IsSubgroup(J,CommutatorSubgroup(F,M))
         or not IsSubgroup(J,CommutatorSubgroup(H,N)) then Print("FAIL sec1 identities ",[n,i],"\n"); ct[8]:=ct[8]+1; fi;
      Q:=ClosureGroup(H,Concatenation(List(GeneratorsOfGroup(D),d->[Comm(Comm(d,t),t),Comm(d,t)^2])));
      if ClosureGroup(K,H)<>Q then Print("FAIL KH/H ",[n,i],"\n"); ct[8]:=ct[8]+1; fi;
      if ClosureGroup(H,List(GeneratorsOfGroup(D),d->Comm(d,t)))<>ClosureGroup(H,F) then
        Print("FAIL DeltaU=X0/H ",[n,i],"\n"); ct[8]:=ct[8]+1; fi;
      if ClosureGroup(H,List(GeneratorsOfGroup(M),d->Comm(d,t)))<>DerivedSubgroup(P) then
        Print("FAIL DeltaY=X/H ",[n,i],"\n"); ct[8]:=ct[8]+1; fi;
      # Lemma 1 and Lemma 6 on each line with an exterior involution
      for G in Filtered(MaximalSubgroups(P),z->IsSubgroup(z,N)) do
        g:=First(iv,z->z in G and not z in N);
        if g=fail then continue; fi;
        ct[3]:=ct[3]+1;
        C:=DerivedSubgroup(G);
        if RR(G)<>ClosureGroup(CommutatorSubgroup(C,N),FrattiniSubgroup(C)) then
          Print("FAIL Lemma1 R formula ",[n,i],"\n"); ct[8]:=ct[8]+1; fi;
        if not IsSubgroup(RR(G),K) then Print("FAIL monotone ",[n,i],"\n"); ct[8]:=ct[8]+1; fi;
        if IsElementaryAbelian(D/F) and Exponent(N/F)=4 and IsSubgroup(D,C) then
          ct[4]:=ct[4]+1;
          if E0(G)<>ClosureGroup(D,[t^2,g]) or E0(N)<>ClosureGroup(D,t^2) then
            Print("FAIL Lemma6 ",[n,i],"\n"); ct[8]:=ct[8]+1; fi;
        fi;
        # Lemma 3-type: m_v^2 in F when D/F elementary, N/F exponent 4
        if IsElementaryAbelian(D/F) and Exponent(N/F)=4 then
          x:=g; if not x in M then x:=g*t^-2; fi;
          if x in M then ct[5]:=ct[5]+1; if not x^2 in F then Print("FAIL m_v^2 ",[n,i],"\n"); ct[8]:=ct[8]+1; fi; fi;
        fi;
      od;
    od;
  od;
  Print("n=",n," ids ",ids[1],"..",ids[Length(ids)]," [groups,markings,lines,L6 tests,mv tests,-,-,FAILS]=",ct," ms=",Runtime()-start,"\n");
end;;
Screen(16,[1..14],60000);
Screen(32,[1..51],60000);
Screen(64,[1..267],150000);
Screen(128,[1..2328],200000);
Screen(256,[1..56092],120000);
Print("DONE verify_lemmas\n");
QUIT;
