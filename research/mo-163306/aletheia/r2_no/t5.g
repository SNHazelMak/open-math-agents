SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
T0 := Runtime();;
Ck := function(L,k) return Number(L, x->IsOne(x^(2^k))); end;;
st := rec(case2:=0, cl2e2:=0, Esub_bad:=0, Hk_checked:=0, Hk_bad:=0, prof:=0, prof_bad:=0,
          eqder:=0, eqder_bad:=0, last:=0);;
Scan := function(n, ids, cap)
  local id,P,A,f,Ms,Ns,N,M,D,K,Gs,Q,fp,Gl,Ml,Nl,Dl,Pl,ex,k,E,H,hD,img,ok,cls,ord,inV,inZ,proj,
        a,z,al,I,ID,cosets,v,G,F,b,c,sgen,ders;
  for id in ids do
    if Runtime()-T0 > cap then Print("TIMECAP at ",[n,id],"\n"); return; fi;
    st.last := [n,id];
    P := SmallGroup(n,id);
    A := P/DerivedSubgroup(P);
    if Exponent(A)<4 then continue; fi;
    f := NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
    Ms := Set(List(GQuotients(A,CyclicGroup(4)),q->PreImage(f,Kernel(q))));
    Ns := Set(List(GQuotients(A,ElementaryAbelianGroup(4)),q->PreImage(f,Kernel(q))));
    fp := FrattiniSubgroup(P);
    cls := NilpotencyClassOfGroup(P);
    Pl := AsList(P);
    ex := Exponent(P); ex := Log(ex,2);
    for N in Ns do
      Q := NaturalHomomorphismByNormalSubgroup(P,N);
      Gs := List(Filtered(AsList(Image(Q)),x->not IsOne(x)),x->PreImage(Q,Group(x)));
      for M in Ms do
        if Size(M)<>Size(N) then continue; fi;
        K := ClosureGroup(M,fp);
        if IsSubgroup(K,N) then continue; fi;
        st.case2 := st.case2+1;
        D := Intersection(M,N);
        # ---- Prop 2 test: M'=N' => |G_i'| = |F| * |<[a,x_i]> F / F| ; and equal |G_i'| => |P':F| in {1,4}
        if n<=128 and DerivedSubgroup(M)=DerivedSubgroup(N) then
          F := DerivedSubgroup(M);
          ders := List(Gs, G->Size(DerivedSubgroup(G)));
          a := First(AsList(N), x->not x in K);
          b := List(Gs, G->First(AsList(G), x->x in M and not x in D));
          ok := ForAll([1..3], i-> ders[i] = Size(ClosureGroup(F, Comm(a,b[i]))));
          if Length(Set(ders))=1 and not Index(DerivedSubgroup(P),F) in [1,4] then ok := false; fi;
          if IdGroup(M)=IdGroup(N) then st.eqder := st.eqder+1; fi;
          if not ok then st.eqder_bad := st.eqder_bad+1; Print("FAIL Prop2 ",[n,id],"\n"); fi;
        fi;
        # ---- Theorem 5 tests
        if cls<=2 and Exponent(DerivedSubgroup(P))<=2 then
          st.cl2e2 := st.cl2e2+1;
          Ml := AsList(M); Nl := AsList(N); Dl := AsList(D);
          Gl := List(Gs, AsList);
          hD := NaturalHomomorphismByNormalSubgroup(P,D);
          for k in [2..Maximum(2,ex)] do
            E := Filtered(Pl, x->IsOne(x^(2^k)));
            if Size(Group(E))<>Length(E) then st.Esub_bad := st.Esub_bad+1; Print("FAIL Esub ",[n,id,k],"\n"); fi;
            if Ck(Ml,k)=Ck(Nl,k) and Length(Set(List(Gl,L->Ck(L,k))))=1 then
              st.Hk_checked := st.Hk_checked+1;
              H := Image(hD, Group(E));
              inV := Size(Image(hD, Intersection(Group(E),M)));
              inZ := Size(Image(hD, Intersection(Group(E),N)));
              ok := (Size(H)=1) or (Size(H)=16) or (Size(H)=8 and inZ=2 and inV=2 and Size(Intersection(Group(E),K))<Length(E));
              if not ok then st.Hk_bad := st.Hk_bad+1; Print("FAIL Hk ",[n,id,k,Size(H),inV,inZ],"\n"); fi;
            fi;
          od;
          # full profile equality (all k>=1)
          if ForAll([1..ex], k-> Ck(Ml,k)=Ck(Nl,k) and Length(Set(List(Gl,L->Ck(L,k))))=1) then
            st.prof := st.prof+1;
            I := X->Number(X, x->IsOne(x^2));
            ID := I(Dl);
            # cosets C(0,v): elements of M outside D on each line
            al := List(Gl, L->I(Filtered(L, x->x in M and not x in D)));
            a := First(Pl, x-> not x in K and IsOne(x^4));
            ok := a<>fail and Length(Set(al))=1 and ID = 3*al[1]
                  and Size(ClosureGroup(D, Filtered(Pl,x->IsOne(x^4))))=n and not IsAbelian(D);
            Print("PROF ",[n,id]," IdM=",IdGroup(M)," IdN=",IdGroup(N)," I(D)=",ID," alpha=",al," ok=",ok,"\n");
            if not ok then st.prof_bad := st.prof_bad+1; Print("FAIL Thm5 ",[n,id],"\n"); fi;
          fi;
        fi;
      od;
    od;
  od;
end;;
Scan(32,[1..51],10^9);
Print("after32 ",st,"\n");
Scan(64,[1..267],10^9);
Print("after64 ",st,"\n");
Scan(128,[1..2328],480000);
Print("SUMMARY ",st,"\n");
QUIT;
