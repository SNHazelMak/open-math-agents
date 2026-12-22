SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
T0 := Runtime();;
Scan2 := function(n, ids, cap)
  local id,P,A,f,Ms,Ns,N,M,D,K,Gs,Q,a,b,c,MN,PD,fp,st,G,x,iso,act,B,hB,al,ker,cnt,m,Ps;
  st := rec(case2:=0, bad:=0, iso2:=0, trivial:=0, faithful:=0, order2:=0, smallNder:=0, last:=0);
  for id in ids do
    if Runtime()-T0 > cap then Print("TIMECAP at ",[n,id],"\n"); break; fi;
    st.last := id;
    P := SmallGroup(n,id);
    A := P/DerivedSubgroup(P);
    if Exponent(A)<4 then continue; fi;
    f := NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
    Ms := Set(List(GQuotients(A,CyclicGroup(4)),q->PreImage(f,Kernel(q))));
    Ns := Set(List(GQuotients(A,ElementaryAbelianGroup(4)),q->PreImage(f,Kernel(q))));
    fp := FrattiniSubgroup(P);
    for N in Ns do
      Q := NaturalHomomorphismByNormalSubgroup(P,N);
      Gs := List(Filtered(AsList(Image(Q)),x->not IsOne(x)),x->PreImage(Q,Group(x)));
      for M in Ms do
        if Size(M)<>Size(N) then continue; fi;
        K := ClosureGroup(M,fp);
        if IsSubgroup(K,N) then continue; fi;
        st.case2 := st.case2+1;
        D := Intersection(M,N);
        MN := ClosureGroup(DerivedSubgroup(M),DerivedSubgroup(N));
        a := First(GeneratorsOfGroup(N), x-> not x^2 in D);
        if a=fail then a := First(AsList(N), x-> not x^2 in D); fi;
        b := First(AsList(M), x->not x in D);
        c := First(AsList(M), x->not x in ClosureGroup(D,b));
        # N1: K' <= M'N';  P' = M'N'<[a,b],[a,c]>;  [a,x]^2 in M'N' for x in M; P'/M'N' elementary abelian of order <= 4
        if not IsSubgroup(MN, DerivedSubgroup(K))
           or DerivedSubgroup(P) <> ClosureGroup(MN,[Comm(a,b),Comm(a,c)])
           or not ForAll(GeneratorsOfGroup(M), x->Comm(a,x)^2 in MN)
           or not IsSubgroup(MN, Group(List(GeneratorsOfGroup(DerivedSubgroup(P)),y->y^2), One(P)))
           or Index(DerivedSubgroup(P),MN) > 4 then
          st.bad := st.bad+1; Print("FAIL N1 ",[n,id],"\n");
        fi;
        if n<=128 and IdGroup(M)=IdGroup(N) then
          st.iso2 := st.iso2+1;
          # action of P/N on B=N/N'
          hB := NaturalHomomorphismByNormalSubgroup(N,DerivedSubgroup(N));
          B := Image(hB);
          al := List(Gs, G->First(AsList(G),x->not x in N));
          ker := List(al, x->Number(AsList(B), y->Comm(PreImagesRepresentative(hB,y),x) in DerivedSubgroup(N)));
          act := Number(al, x->ForAll(GeneratorsOfGroup(N), y->Comm(y,x) in DerivedSubgroup(N)));
          if act=3 then st.trivial:=st.trivial+1; elif act=0 then st.faithful:=st.faithful+1; else st.order2:=st.order2+1; fi;
          # D-formula check
          if List(Gs,G->Index(G,DerivedSubgroup(G))) <> 2*ker then st.bad:=st.bad+1; Print("FAIL Dformula ",[n,id],"\n"); fi;
          if act=1 and Length(Set(ker))=1 then st.bad:=st.bad+1; Print("FAIL dichotomy ",[n,id],"\n"); fi;
          if Size(DerivedSubgroup(N))<=2 then
            st.smallNder := st.smallNder+1;
            Ps := Difference(AsList(P),AsList(N));
            m := Minimum(List(Ps,Order));
            Print("SMALLNDER ",[n,id]," |N'|=",Size(DerivedSubgroup(N))," m=",m," MNcentralInK=",IsSubgroup(Centre(K),MN),
              " G=",List(Gs,IdGroup)," act=",act,"\n");
          fi;
        fi;
      od;
    od;
  od;
  Print("SUMMARY2 ",n," ",st,"\n");
end;;
Scan2(16,[1..14],10^9); Scan2(32,[1..51],10^9); Scan2(64,[1..267],10^9);
QUIT;
