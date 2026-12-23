# Verifier screen for r11_no/draft_2.md: general identities behind section 1 and
# Lemmas 1, 6, 7, 10 on Case-2 markings (P,M,N): P/M ~ C4, P/N ~ C2^2, |P:M cap N|=16.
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
FAILS:=0;;
Bad:=function(s,n,i) Print("FAIL ",s," ",[n,i],"\n"); FAILS:=FAILS+1; end;;
Screen:=function(n,ids,cap)
  local start,ct,i,P,mk,M,N,D,F,H,J,K,t,X0,X,G,g,C,ivs,Cs,el,m,w,e,EL,Y,good,a;
  start:=Runtime(); ct:=List([1..9],i->0);
  for i in ids do
    if Runtime()-start>cap then Print("  cap reached before id ",i,"\n"); break; fi;
    P:=SmallGroup(n,i);
    if Rank(P)<3 or Maximum(Concatenation([1],AbelianInvariants(P)))<4 then continue; fi;
    ct[1]:=ct[1]+1; EL:=Elements(P);
    for mk in Markings(P) do
      M:=mk[1]; N:=mk[2]; D:=Intersection(M,N); F:=DerivedSubgroup(N); H:=DerivedSubgroup(M);
      J:=Intersection(H,F); K:=RR(N); X0:=ClosureGroup(H,F); X:=DerivedSubgroup(P);
      ct[2]:=ct[2]+1;
      t:=First(EL,z->z in N and not z^2 in D);
      good:=IsElementaryAbelian(D/F) and Exponent(N/F)=4;
      Cs:=[];
      for G in Filtered(MaximalSubgroups(P),z->IsSubgroup(z,N)) do
        ct[3]:=ct[3]+1;
        C:=DerivedSubgroup(G); Add(Cs,C);
        g:=First(EL,z->z in G and not z in N);
        # sec1: C_v/F = (sigma_v-1)Y for any exterior g
        if C<>ClosureGroup(F,List(GeneratorsOfGroup(N),y->Comm(y,g))) then Bad("Cv formula",n,i); fi;
        if not IsSubgroup(D,C) then Bad("Cv<=D",n,i); fi;
        ivs:=Filtered(EL,z->z in G and not z in N and Order(z)=2);
        for g in ivs do
          ct[4]:=ct[4]+1;
          # Lemma 1 formula for R(G_v)
          if RR(G)<>ClosureGroup(CommutatorSubgroup(C,N),FrattiniSubgroup(C)) then Bad("R(Gv)",n,i); fi;
          # g_v = m_v t^{2eps}
          if g in M then m:=g; elif g*t^-2 in M then m:=g*t^-2; else Bad("shift",n,i); continue; fi;
          w:=Comm(t^2,g); e:=Comm(t,g);
          if w<>e^t*e then Bad("w=e^t e",n,i); fi;
          if good then
            ct[5]:=ct[5]+1;
            if not w in F then Bad("w in F",n,i); fi;
            if not m^2 in Intersection(F,FrattiniSubgroup(M)) then Bad("m^2 in T",n,i); fi;
            if not e^2 in J and IsElementaryAbelian(X/H) then Bad("e^2 in J",n,i); fi;
            if IsSubgroup(D,C) and (E0(G)<>ClosureGroup(D,[t^2,g]) or E0(N)<>ClosureGroup(D,t^2)) then Bad("Lemma6",n,i); fi;
          fi;
          if m<>g and t^4=One(P) then
            ct[6]:=ct[6]+1;
            if m^2<>w^-1 then Bad("m^2=w^-1",n,i); fi;
            if IsElementaryAbelian(F) and m^2<>w then Bad("m^2=w",n,i); fi;
          fi;
        od;
      od;
      # sec1: X = X0 * sum C_v ; [F,M],[H,N],D' <= J; KH/H = Delta^2 U + 2 Delta U
      if X<>ClosureGroup(X0,Concatenation(List(Cs,GeneratorsOfGroup))) then Bad("X=X0+sum Cv",n,i); fi;
      if not IsSubgroup(J,CommutatorSubgroup(F,M)) or not IsSubgroup(J,CommutatorSubgroup(H,N))
         or not IsSubgroup(J,DerivedSubgroup(D)) then Bad("J identities",n,i); fi;
      if ClosureGroup(K,H)<>ClosureGroup(H,Concatenation(List(GeneratorsOfGroup(D),d->[Comm(Comm(d,t),t),Comm(d,t)^2]))) then Bad("KH",n,i); fi;
      # Lemma 3/7 inputs: Phi(D) <= T=A cap F when D/F elementary; Y = <tF> + D/F when t^4 in F
      if good then
        ct[7]:=ct[7]+1;
        if not IsSubgroup(Intersection(FrattiniSubgroup(M),F),FrattiniSubgroup(D)) then Bad("Phi(D)<=T",n,i); fi;
        if Index(N,ClosureGroup(D,t))<>1 or not t^4 in F then Bad("direct sum",n,i); fi;
      fi;
      # Lemma 2/sec 1 consistency: rank of delta_v on W equal for v (needs M~N); record only
      if IsomorphismGroups(M,N)<>fail then ct[8]:=ct[8]+1;
        # |C_v| equal across lines when overgroups' derived subgroups... record whether Cv orders equal
        if Length(Set(List(Cs,Size)))=1 then ct[9]:=ct[9]+1; fi;
      fi;
    od;
  od;
  Print("n=",n," ids ",ids[1],"..",ids[Length(ids)],
        " [groups,markings,lines,exterior involutions,good tests,t^4=1 shifts,good markings,M~N markings,M~N equal |Cv|]=",ct,
        " FAILS=",FAILS," ms=",Runtime()-start,"\n");
end;;
Screen(16,[1..14],60000);
Screen(32,[1..51],60000);
Screen(64,[1..267],120000);
Screen(128,[1..2328],150000);
Screen(256,[1..56092],150000);
Print("DONE verify2_lemmas FAILS=",FAILS,"\n");
QUIT;
