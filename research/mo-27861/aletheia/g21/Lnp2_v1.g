# Driver: expects ORDERS, DOSUCC, MAXR, MAXRSUCC, MAXT defined before reading.
Read("../screenlib.g");; ScreenSelfTest();
Read("Lnp2_vlib.g");;
SizeScreen([200,100]);;
tot:=rec(inputs:=0,withMover:=0,tests:=0,badstrict:=0,badtests:=0,succ:=0,succlocal:=0,succtests:=0,succmovers:=0,
         rankchecks:=0,cond1fail_out:=0,nondirect_out:=0);
for n in ORDERS do
  for id in [1..NumberSmallGroups(n)] do
    P:=SmallGroup(n,id);
    if IsAbelian(P) then continue; fi;
    for N in NormalSubgroups(P) do
      if Size(N)=1 or Size(N)=n then continue; fi;
      pi:=NaturalHomomorphismByNormalSubgroup(P,N); Q:=Image(pi);
      if IsAbelian(Q) or not IsSubgroup(Centre(Q),DerivedSubgroup(Q)) then continue; fi;
      if not IsSubgroup(Centre(P),Centre(N)) then continue; fi;
      for K in ComplementClassesRepresentatives(P,N) do
        if not IsSubgroup(Centre(P),DerivedSubgroup(K)) then continue; fi;
        F:=Intersection(N,Centralizer(P,K));
        js:=VJs(N,F);
        st:=VLocal(P,N,K,js[1],js[2],MAXR);
        tot.inputs:=tot.inputs+1;
        if st.movers>0 then tot.withMover:=tot.withMover+1; fi;
        tot.tests:=tot.tests+st.tests; tot.badstrict:=tot.badstrict+st.badstrictfail;
        tot.badtests:=tot.badtests+st.badtests;
        if DOSUCC and st.Rsize<=MAXRSUCC then
          S:=VSucc(P,N,K);
          T:=S.T; Np:=S.N; Kp:=S.K; Jp:=S.J;
          if not IsSubgroup(Centre(T),Centre(Np)) then Error("Z(N+)<=Z(P+) fails"); fi;
          if not IsSubgroup(Centre(T),DerivedSubgroup(Kp)) then Error("s+(Q') central fails"); fi;
          Fp:=Intersection(Np,Centralizer(T,Kp));
          if not IsSubgroup(Fp,Jp) or not IsNormal(Np,Jp) then Error("J+"); fi;
          if not VCond1(Np,Fp,Jp) then Error("(1) fails at output"); fi;
          if Fp<>Np then tot.nondirect_out:=tot.nondirect_out+1; fi;
          # (3) and rank identity, elementwise over R(P)
          natC:=NaturalHomomorphismByNormalSubgroup(N,Centre(N));
          Kd:=GeneratorsOfGroup(DerivedSubgroup(K));
          Jl:=AsList(Jp);
          for g in AsList(S.R) do
            ge:=Image(S.iso,Image(S.e2,Image(S.isoA,g)));
            if (ge in Fp)<>ForAll(Kd,z->Image(g,z)=z) then Error("(3) fails"); fi;
            if not ge in Fp then
              if Size(Set(Jl,j->ge*j*ge^-1*j^-1))<>VDisp(g,N,natC) then Error("rank identity"); fi;
              tot.rankchecks:=tot.rankchecks+1;
            fi;
          od;
          tot.succ:=tot.succ+1;
          if Size(T)<=MAXT then
            js2:=VJs(Np,Fp);
            if not ForAny(js2[1],J->J=Jp) then Error("J+ not among good"); fi;
            st2:=VLocal(T,Np,Kp,js2[1],js2[2],MAXR);
            tot.succlocal:=tot.succlocal+1; tot.succtests:=tot.succtests+st2.tests;
            tot.succmovers:=tot.succmovers+st2.movers;
            tot.badstrict:=tot.badstrict+st2.badstrictfail; tot.badtests:=tot.badtests+st2.badtests;
            Print("succ ",[n,id,Size(N),IdGroup(Q),st.Rsize,Size(T),Size(Jp),Size(Fp),Size(Np),st2.Rsize,st2.movers,st2.tests,st2.sampled],"\n");
          fi;
        fi;
      od;
    od;
  od;
  Print("done order ",n," ",tot,"\n");
od;
Print("V1 PASS ",tot,"\n");
QUIT_GAP(0);
