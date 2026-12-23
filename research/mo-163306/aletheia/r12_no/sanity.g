# Round 12 NO sanity checks.  Local consistency checks of the lemmas in
# draft_1.md on small groups / small modules.  NOT a witness search.
SizeScreen([4000,24]);
LoadPackage("smallgrp");
T0 := Runtime();
CAP := 480000;   # ms CPU guard for the whole file (8 min)
ok := function() return Runtime()-T0 < CAP; end;

# ---------- C1: product-square identity (Lemma 14 gap) ----------
# if [f,h] is central then (hf)^2 = h^2 f^2 [f,h]^f  (= h^2 f^2 [f,h])
c1 := function(ords)
  local n, i, G, el, Z, h, f, c, tests, fails, nc, ncfail;
  tests:=0; fails:=0; nc:=0; ncfail:=0;
  for n in ords do
    for i in [1..NrSmallGroups(n)] do
      if not ok() then return [tests,fails,nc,ncfail,"capped"]; fi;
      G:=SmallGroup(n,i); el:=AsList(G); Z:=Centre(G);
      for h in el do for f in el do
        c:=Comm(f,h);
        if c in Z then
          tests:=tests+1;
          if (h*f)^2 <> h^2*f^2*c^f then fails:=fails+1; fi;
        else
          nc:=nc+1;
          if (h*f)^2 <> h^2*f^2*c^f then ncfail:=ncfail+1; fi;
        fi;
      od; od;
    od;
  od;
  return [tests,fails,nc,ncfail];
end;
Print("C1 product-square [central tests, fails, noncentral pairs, noncentral failures] = ",
      c1([16,32]), "\n");

# ---------- C2: commutator square identities ----------
c2 := function(ords)
  local n,i,G,el,a,b,tests,fails;
  tests:=0; fails:=0;
  for n in ords do for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i); el:=AsList(G);
    for a in el do for b in el do
      tests:=tests+1;
      if Comm(a^2,b) <> Comm(a,b)^a*Comm(a,b) then fails:=fails+1; fi;
      if Comm(a,b^2) <> Comm(a,b)*Comm(a,b)^b then fails:=fails+1; fi;
    od; od;
  od; od;
  return [tests,fails];
end;
Print("C2 [a^2,b]=[a,b]^a[a,b], [a,b^2]=[a,b][a,b]^b [tests,fails] = ", c2([16,32]), "\n");

# helpers
CommSub := function(G,A,B) return CommutatorSubgroup(A,B); end;
Rfun := function(Y) local Yp; Yp:=DerivedSubgroup(Y);
  return ClosureGroup(CommutatorSubgroup(Yp,Y), FrattiniSubgroup(Yp)); end;

# ---------- C3: Phi(G)=Phi(N)[N,g] for involution g outside index-2 N (r9 L3)
# ---------- C5: R(G) = [G',N]Phi(G') (r11 Lemma 1)
c35 := function(ords)
  local n,i,G,maxs,N,invs,g,t3,f3,t5,f5,ctrl,ctrlfail,x,PhiG;
  t3:=0;f3:=0;t5:=0;f5:=0;ctrl:=0;ctrlfail:=0;
  for n in ords do for i in [1..NrSmallGroups(n)] do
    if not ok() then return [t3,f3,t5,f5,ctrl,ctrlfail,"capped"]; fi;
    G:=SmallGroup(n,i);
    if IsAbelian(G) then continue; fi;
    maxs:=MaximalSubgroups(G);
    PhiG:=FrattiniSubgroup(G);
    for N in maxs do
      invs:=Filtered(AsList(G), x-> not x in N and x^2=One(G));
      if Length(invs)>0 then
        g:=invs[1];
        t3:=t3+1;
        if PhiG <> ClosureGroup(FrattiniSubgroup(N),
             CommutatorSubgroup(N,Group(g))) then f3:=f3+1; fi;
        t5:=t5+1;
        if Rfun(G) <> ClosureGroup(CommutatorSubgroup(DerivedSubgroup(G),N),
             FrattiniSubgroup(DerivedSubgroup(G))) then f5:=f5+1; fi;
      else
        # control: an element outside N that is not an involution
        x:=First(AsList(G), x-> not x in N);
        ctrl:=ctrl+1;
        if PhiG <> ClosureGroup(FrattiniSubgroup(N),
             CommutatorSubgroup(N,Group(x))) then ctrlfail:=ctrlfail+1; fi;
      fi;
    od;
  od; od;
  return [t3,f3,t5,f5,ctrl,ctrlfail];
end;
Print("C3/C5 [Phi tests, fails, R tests, fails, no-involution controls, control mismatches] = ",
      c35([16,32,64]), "\n");

# ---------- C4: Phi(P) = prod Phi(G_v) when P/N = C2^2 (covering argument)
c4 := function(ords)
  local n,i,P,Ns,N,hom,Q,Gs,tests,fails;
  tests:=0;fails:=0;
  for n in ords do for i in [1..NrSmallGroups(n)] do
    if not ok() then return [tests,fails,"capped"]; fi;
    P:=SmallGroup(n,i);
    Ns:=Filtered(NormalSubgroups(P), N-> Index(P,N)=4 and
          IsElementaryAbelian(P/N));
    for N in Ns do
      hom:=NaturalHomomorphismByNormalSubgroup(P,N);
      Gs:=List(Filtered(MaximalSubgroups(Image(hom)),x->true),
               x->PreImage(hom,x));
      tests:=tests+1;
      if FrattiniSubgroup(P) <> ClosureGroup(ClosureGroup(
           FrattiniSubgroup(Gs[1]),FrattiniSubgroup(Gs[2])),
           FrattiniSubgroup(Gs[3])) then fails:=fails+1; fi;
    od;
  od; od;
  return [tests,fails];
end;
Print("C4 Phi(P)=prod Phi(G_v) [tests,fails] = ", c4([16,32,64]), "\n");

# ---------- C6: H abelian normal, [H,M] central => [H,M] = prod_s [H,s] over a
# generating set, and h->[h,m] is a homomorphism with kernel C_H(m) (Lemma 17 gap)
c6 := function(ords)
  local n,i,M,Z,Hs,H,gens,prod,tests,fails,m,homfail,h1,h2,CH,kerok;
  tests:=0;fails:=0;homfail:=0;kerok:=0;
  for n in ords do for i in [1..NrSmallGroups(n)] do
    if not ok() then return [tests,fails,homfail,kerok,"capped"]; fi;
    M:=SmallGroup(n,i); Z:=Centre(M);
    Hs:=Filtered(NormalSubgroups(M), H-> IsAbelian(H) and
          IsSubgroup(Z,CommutatorSubgroup(H,M)));
    gens:=MinimalGeneratingSet(M);
    for H in Hs do
      tests:=tests+1;
      prod:=TrivialSubgroup(M);
      for m in gens do prod:=ClosureGroup(prod,CommutatorSubgroup(H,Group(m))); od;
      if prod<>CommutatorSubgroup(H,M) then fails:=fails+1; fi;
      m:=gens[1];
      for h1 in GeneratorsOfGroup(H) do for h2 in GeneratorsOfGroup(H) do
        if Comm(h1*h2,m)<>Comm(h1,m)*Comm(h2,m) then homfail:=homfail+1; fi;
      od; od;
      CH:=Centralizer(H,m);
      if ForAll(CH, h->Comm(h,m)=One(M)) then kerok:=kerok+1; fi;
    od;
  od; od;
  return [tests,fails,homfail,kerok];
end;
Print("C6 [pairs (M,H), prod-over-generators fails, hom fails, kernel-contains-centralizer ok] = ",
      c6([16,32,64]), "\n");

# ---------- C7: exponent-4 doubling (Lemma 15 gap) ----------
c7 := function()
  local A,el,y,z,f4,f8,B,elB;
  A:=AbelianGroup([4,4,2,2]); el:=AsList(A); f4:=0;
  for y in el do for z in el do
    if (y^2=One(A)) <> ((y*z^2)^2=One(A)) then f4:=f4+1; fi;
  od; od;
  B:=AbelianGroup([8,2]); elB:=AsList(B); f8:=0;
  for y in elB do for z in elB do
    if (y^2=One(B)) <> ((y*z^2)^2=One(B)) then f8:=f8+1; fi;
  od; od;
  return [Size(A)^2,f4,Size(B)^2,f8];
end;
Print("C7 doubling [pairs in C4^2xC2^2, fails, pairs in C8xC2, fails(expected >0)] = ", c7(), "\n");

# ---------- C8: module profiles (r9 Lemma 4, r11 Lemma 2) ----------
# p, r commuting square-zero on F2^n, q = p+r+pr. Hypotheses: equal positive
# ranks; E = ker(phi) hyperplane with phi p = phi r = 0.
# profile = [rank, dim L, dim S, rank(pr)], plus classification checks.
F2 := GF(2);
Jrep := function(n,k)  # k Jordan blocks of size 2
  local m,j; m:=NullMat(n,n,F2);
  for j in [1..k] do m[2*j-1][2*j]:=One(F2); od; return m; end;
centbasis := function(p,n)
  local vars, eqs, i, j, X, sol, basis, mats;
  basis:=[];
  for i in [1..n] do for j in [1..n] do
    X:=NullMat(n,n,F2); X[i][j]:=One(F2); Add(basis,X); od; od;
  # linear map X -> Xp - pX
  mats:=List(basis, X-> Concatenation(X*p - p*X));
  sol:=NullspaceMat(mats);
  return List(sol, s-> Sum([1..Length(s)], k-> s[k]*basis[k]));
end;
spanDim := function(vs,n) if Length(vs)=0 then return 0; fi; return RankMat(vs); end;
c8 := function(n)
  local k,p,cb,V,r,q,rk,phis,phi,Ebasis,imgs,L,S,dL,dS,profiles,bad,
        allowed,rec0,pr,Ip,Ir,Iq,Ls,Ss,fixedL,faithE,nE,c,coeffs,count,
        IvEqS, meetS, all;
  profiles:=[]; bad:=[]; count:=0;
  phis:=Filtered(Tuples([Zero(F2),One(F2)],n), x->not IsZero(x));
  for k in [1..Int(n/2)] do
    p:=Jrep(n,k);
    cb:=centbasis(p,n);
    for coeffs in Tuples([Zero(F2),One(F2)],Length(cb)) do
      if not ok() then Add(bad,"capped"); return [profiles,bad,count]; fi;
      if Length(cb)=0 then r:=NullMat(n,n,F2);
      else r:=Sum([1..Length(cb)],j->coeffs[j]*cb[j]); fi;
      if not IsZero(r*r) then continue; fi;
      q:=p+r+p*r;
      rk:=RankMat(p);
      if RankMat(r)<>rk or RankMat(q)<>rk then continue; fi;
      for phi in phis do
        if not IsZero(phi*p) or not IsZero(phi*r) then continue; fi;
        count:=count+1;
        Ebasis:=NullspaceMat(TransposedMat([phi]));   # rows e with e.phi=0
        # column convention: vectors are columns; map is M*v. Use v as list.
        Ip:=List(IdentityMat(n,F2), v->p*v);
        Ir:=List(IdentityMat(n,F2), v->r*v);
        Iq:=List(IdentityMat(n,F2), v->q*v);
        L:=Concatenation(Ip,Ir,Iq);
        S:=Concatenation(List(Ebasis,e->p*e),List(Ebasis,e->r*e),List(Ebasis,e->q*e));
        dL:=spanDim(L,n); dS:=spanDim(S,n);
        pr:=RankMat(p*r);
        faithE:=ForAll([p,r,q], m-> ForAny(Ebasis, e-> not IsZero(m*e)));
        fixedL:= dL=0 or ForAll([p,r], m->ForAll(L, v->IsZero(m*v)));
        rec0:=[rk,dL,dS,pr];
        if not rec0 in profiles then Add(profiles,rec0); fi;
        if dS=0 or dL<2 then continue; fi;   # hypotheses S<>0, dim L>=2
        if not faithE then Add(bad,["notfaithfulE",rec0]); fi;
        # classification
        if pr>0 then
          allowed := rk=2 and dL=3 and (dS=1 or dS=3);
          if n=4 then allowed := rk=2 and dL=3 and dS=1; fi;
        elif rk=1 then
          allowed := dL=2 and dS=2 and fixedL;
          # common kernel
          allowed := allowed and RankMat(Concatenation(
             NullspaceMat(TransposedMat(p)),NullspaceMat(TransposedMat(r))))=n-1;
        else
          allowed := fixedL and ((dL=2 and dS=2) or (dL=3 and dS=2 and n=5));
          if allowed and dL=3 then
            # row 8: exactly one I_v equals S, others meet S in distinct lines
            Ss:=List([Ip,Ir,Iq], I->spanDim(Concatenation(I,S),n));
            IvEqS:=Number(Ss, x->x=dS);
            allowed := IvEqS=1 and Number(Ss,x->x=3)=2;
          fi;
          if allowed and dL=2 and n=4 then
            allowed := ForAll([Ip,Ir,Iq], I->spanDim(Concatenation(I,S),n)=2);
          fi;
        fi;
        if not allowed then Add(bad,["unclassified",rec0,fixedL]); fi;
      od;
    od;
  od;
  return [profiles,bad,count];
end;
for n in [2,3,4,5] do
  res:=c8(n);
  Print("C8 dim ",n,": configurations=",res[3],
        " profiles [rank,dimL,dimS,rank(pr)]=",Set(res[1]),
        " violations=",res[2],"\n");
od;
Print("total CPU ms = ", Runtime()-T0, "\n");
Print("SANITY DONE\n");
QUIT;
