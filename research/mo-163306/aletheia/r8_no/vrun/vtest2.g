SizeScreen([4000,24]);; LoadPackage("smallgrp");;
# Verifier's independent lemma tests on Case-2 markings (P,M,N): P/M=C4, P/N=C2^2, MN=P (M ~ N NOT required).
cnt := rec(); bad := [];
Inc := function(k) if not IsBound(cnt.(k)) then cnt.(k):=0; fi; cnt.(k):=cnt.(k)+1; end;
Chk := function(k,ok,info) Inc(Concatenation(k,"_tested")); if not ok then Inc(Concatenation(k,"_FAIL")); Add(bad,[k,info]); fi; end;
Rk := G -> Length(AbelianInvariants(G/FrattiniSubgroup(G)));
dd := G -> Rk(G);
Rf := G -> ClosureGroup(CommutatorSubgroup(DerivedSubgroup(G),G), FrattiniSubgroup(DerivedSubgroup(G)));
Wf := Y -> ClosureGroup(FrattiniSubgroup(FrattiniSubgroup(Y)), CommutatorSubgroup(FrattiniSubgroup(Y),Y));
Pw := function(G,k) return Subgroup(G, List(AsList(G), g->g^k)); end;
TestMarking := function(P,M,N,id)
  local D,F,H,X,J,t,x,y,us,G,A,v,u,Av2,triv,phN,n,Bk,ok,i,T,U,c,S,lines,kers,HF,Y,FN,dims,gN,cntL,cntR,nB,r,dv,QA,k1,k2,R0;
  D:=Intersection(M,N); F:=DerivedSubgroup(N); H:=DerivedSubgroup(M); X:=DerivedSubgroup(P); J:=Intersection(H,F);
  t:=First(GeneratorsOfGroup(N), g-> not g^2 in D);
  x:=First(GeneratorsOfGroup(M), g-> not g in D);
  y:=First(GeneratorsOfGroup(M), g-> not g in ClosureGroup(D,x));
  us:=[x,y,x*y]; G:=List(us,u->ClosureGroup(N,u)); A:=List(G,DerivedSubgroup);
  # Lemma 1: A_v = F <[n,u_v]>
  for v in [1..3] do
    Av2:=ClosureGroup(F, List(GeneratorsOfGroup(N), g->Comm(g,us[v])));
    Chk("L1_Av",Av2=A[v],id);
  od;
  # general Frattini formulas used in Lemma 4
  Chk("L4_PhiM", FrattiniSubgroup(M)=ClosureGroup(H,Concatenation(GeneratorsOfGroup(FrattiniSubgroup(D)),[x^2,y^2])),id);
  Chk("L4_PhiN", FrattiniSubgroup(N)=ClosureGroup(F,Concatenation(GeneratorsOfGroup(FrattiniSubgroup(D)),[t^2])),id);
  # Lemma 7 general (d(H)=2 => [X,H] <= Phi(H)), Lemma 8 general
  if not IsTrivial(H) and dd(H)=2 then
    T:=FrattiniSubgroup(H);
    Chk("L7_XH", IsSubgroup(T,CommutatorSubgroup(X,H)),id);
    Chk("L8_L", ClosureGroup(FrattiniSubgroup(T),CommutatorSubgroup(T,X))=ClosureGroup(FrattiniSubgroup(T),CommutatorSubgroup(T,H)),id);
  fi;
  if not IsTrivial(F) and dd(F)=2 and not IsTrivial(H) and dd(H)=2 and FrattiniSubgroup(H)=FrattiniSubgroup(F) then
    T:=FrattiniSubgroup(H); U:=ClosureGroup(H,F);
    Chk("L7_full", IsSubgroup(T,CommutatorSubgroup(X,U)) and FrattiniSubgroup(U)=T and IsSubgroup(U,CommutatorSubgroup(X,P)),id);
    for v in [1..3] do
      c:=Comm(us[v],t);
      Chk("L7_Av", IsSubgroup(A[v],ClosureGroup(F,c)) and IsSubgroup(ClosureGroup(U,c),A[v]) and c^2 in U
          and FrattiniSubgroup(A[v])=ClosureGroup(T,c^2) and IsSubgroup(T,DerivedSubgroup(A[v])),id);
    od;
  fi;
  triv:=IsSubgroup(F,CommutatorSubgroup(N,P));
  if triv then
    phN:=FrattiniSubgroup(N);
    for v in [1..3] do
      Chk("L4_dG", dd(G[v]) = 1+dd(N)-(function() if us[v]^2 in phN then return 0; else return 1; fi; end)(), id);
    od;
    # s(v+w)=s(v)+s(w)+c mod Phi(N)
    Chk("L4_sadd", (x*y)^2*(x^2*y^2*Comm(x,y))^-1 in phN or (x*y)^2*(x^2*y^2*Comm(y,x))^-1 in phN, id);
    # Lemma 3 pieces
    if Size(H)=Size(F) and Size(X)>Size(F) then
      R0:=Rf(N);
      Chk("L3_X", Index(X,F)=2 and X=ClosureGroup(H,F) and Index(H,J)=2 and CommutatorSubgroup(D,M)=J, id);
      Chk("L3_B0", IsSubgroup(R0,CommutatorSubgroup(F,P)) and IsSubgroup(R0,CommutatorSubgroup(X,N)) and IsSubgroup(R0,CommutatorSubgroup(FrattiniSubgroup(N),P)), id);
      c:=Comm(x,y);
      if ForAny(AsList(H), h-> Order(h)=2 and not h in J) then Chk("L3_c2", c^2 in R0, id); fi;
    fi;
    # Lemma 5 bijection count with n minimal order outside D/F in N/F, n>=4
    QA:=NaturalHomomorphismByNormalSubgroup(N,F);
    n:=Minimum(List(Filtered(AsList(Image(QA)), b-> not b in Image(QA,D)), Order));
    if n>=4 and Size(P)<=256 then
      for v in [1..3] do
        cntL:=Number(Difference(AsList(G[v]),AsList(N)), g-> g^n in F);
        cntR:=Number(AsList(D), d-> (us[v]*d)^n in F);
        Chk("L5_count", cntL=2*cntR, id);
      od;
    fi;
  fi;
  # Lemma 14: all [A_v:F]=2
  if ForAll(A, a->Index(a,F)=2) then
    lines:=List(A, a->a);
    kers:=List(us, u->Subgroup(N, Filtered(AsList(N), g->Comm(g,u) in F)));
    HF:=ClosureGroup(H,F);
    if Length(Set(lines))=1 then
      Chk("L14_common", X=HF and Index(H,J)<=4, id);
    elif Length(Set(kers))=1 then
      Chk("L14_kernel", Index(H,J)<=2 or (IsElementaryAbelian(HF/F) and Index(HF,F) in [4,8]), id);
    else
      Chk("L14_dichotomy", false, id);
    fi;
  fi;
  # Lemma 16 pieces when M'=N'
  if H=F and not IsTrivial(F) then
    QA:=NaturalHomomorphismByNormalSubgroup(N,F);
    n:=Minimum(List(Filtered(AsList(Image(QA)), b-> not b in Image(QA,D)), Order));
    nB:=ClosureGroup(F, List(AsList(N), g->g^n));
    r:=List(us, u->u^n in nB);
    for v in [1..3] do
      Chk("L16_kerr", r[v] = ForAny(AsList(D), d-> (us[v]*d)^n in F), id);
      c:=Comm(us[v],t);
      k1:=Number(AsList(G[v]/A[v]), q->IsOne(q^n));
      k2:=2*Index(N,nB)/Size(ClosureGroup(nB,[c,us[v]^n]))*Size(nB);
      Chk("L16_count", k1=k2, id);
    od;
  fi;
end;
Markings := function(P)
  local Ms,Ns,res,M,N;
  Ms:=List(GQuotients(P,CyclicGroup(4)),Kernel); Ns:=Set(List(GQuotients(P,ElementaryAbelianGroup(4)),Kernel));
  res:=[];
  for M in Ms do for N in Ns do if Size(Intersection(M,N))*16=Size(P) then Add(res,[M,N]); fi; od; od;
  return res;
end;
GroupTests := function(Y,id)
  local C,B,F0,Hd,T;
  B:=FrattiniSubgroup(Y);
  for C in MaximalSubgroups(Y) do
    Chk("L12_le", IsSubgroup(FrattiniSubgroup(C),Wf(Y)), id);
    if Index(C,B)=2 and ForAny(Difference(AsList(C),AsList(B)), z->Order(z)=2) then Chk("L12_eq", FrattiniSubgroup(C)=Wf(Y), id); fi;
    if Index(C,B)>=1 and FrattiniSubgroup(C)=B then Chk("L12_F0", Wf(C)=Wf(Y), id); fi;
  od;
  # Lemma 9 nonabelian part: d(Y')=2, T=Phi(Y') central elementary in Y', Y' nonabelian => [T,Y]=Y'' and |T|<=4
  Hd:=DerivedSubgroup(Y);
  if not IsTrivial(Hd) and dd(Hd)=2 and not IsAbelian(Hd) then
    T:=FrattiniSubgroup(Hd);
    if IsElementaryAbelian(T) and IsSubgroup(Centre(Hd),T) and Size(T)>=4 then
      Chk("L9_nonab", CommutatorSubgroup(T,Y)=DerivedSubgroup(Hd) and Size(T)=4, id);
    fi;
  fi;
end;
start:=Runtime();
for n in [16,32,64,128,256] do
  ids:=[1..NrSmallGroups(n)]; ostart:=Runtime();
  if n=128 then ids:=Filtered(ids,i->i mod 23=1); fi;
  if n=256 then ids:=Filtered(ids,i->i mod 1500=3); fi;
  for i in ids do
    if Runtime()-ostart > 130000 then Print("time cap at ",n," ",i,"\n"); break; fi;
    P:=SmallGroup(n,i);
    if n<=128 then GroupTests(P,[n,i]); fi;
    if Rk(P)>=3 then mks:=Markings(P); if Length(mks)>24 then mks:=mks{[1..24]}; fi; for mk in mks do TestMarking(P,mk[1],mk[2],[n,i]); od; fi;
  od;
  Print("done order ",n," ",cnt,"\n");
od;
Print("FAILURES ",Length(bad)," ",bad{[1..Minimum(20,Length(bad))]},"\n");
QUIT;

