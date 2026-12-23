# Verifier (Lnc ver1) independent harness for the sub-lemmas of Lnc.
# GAP right actions: x^q = q^-1 x q, f*g = "f then g".
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([200,100]);

VStats := rec();
VBump := function(key) if not IsBound(VStats.(key)) then VStats.(key):=0; fi; VStats.(key):=VStats.(key)+1; end;
VFail := function(msg, data) Print("VFAIL ", msg, " ", data, "\n"); VBump("FAIL"); end;

VRel := function(P,N)
  local A,B,h,imgs,gP,ker,g;
  A:=AutomorphismGroup(P);
  B:=Stabilizer(A,N,function(U,a) return Image(a,U); end);
  # kernel of B -> Aut(P/N): a with g^-1*g^a in N for all generators g of P
  gP:=Pcgs(P);
  h:=NaturalHomomorphismByNormalSubgroup(P,N); ker:=B;
  for g in gP do ker:=Stabilizer(ker,Image(h,g),function(x,a) return Image(h,Image(a,PreImagesRepresentative(h,x))); end); od;
  if not ForAll(GeneratorsOfGroup(ker),a->ForAll(gP,g->g^-1*Image(a,g) in N)) then Error("rel"); fi;
  return [A,ker];
end;

VHomCount := function(A, C)
  local a,c,r,x,y;
  a:=AbelianInvariants(A); c:=AbelianInvariants(C); r:=1;
  for x in a do for y in c do r:=r*Gcd(x,y); od; od;
  return r;
end;

VRank := function(C) return Length(Filtered(AbelianInvariants(C), x->x>1)); end;

# Test one split cover P = N : S.  Returns record with output data.
VTest := function(P, N, S, label)
  local p,d,m,Zs,Sd,gN,gS,ZN,C,fixZN,RA,A,R,psi,psis,W,ZR,CW,nu,nuC,q,c,f0,
        FIout,Dplus,kerPlus,CPN,impl,FIin,D,x,n,ok4,B,sB,fixB,h,stab,hom,lhs,
        e,eR,f,fixed,Om,r,rp,Pbar,Nbar,Rbar,res,Rpc,Ri,act,Pp,iPp,Np,Sp,kerD,
        derivB, lifts, outerKer;
  p:=PrimePGroup(P);
  Zs:=Centre(S); Sd:=DerivedSubgroup(S);
  if not ForAll(GeneratorsOfGroup(Zs), z->ForAll(GeneratorsOfGroup(N), n->n^z=n)) then
    VBump("skip_notkillZQ"); return fail; fi;
  d:=RankPGroup(S); m:=Exponent(CommutatorFactorGroup(S));
  gN:=GeneratorsOfGroup(N); gS:=MinimalGeneratingSet(S);
  ZN:=Centre(N); C:=Intersection(Centre(P),N);
  fixZN:=IsSubgroup(Centre(P),ZN);
  RA:=VRel(P,N); A:=RA[1]; R:=RA[2];
  psi:=function(q) return GroupHomomorphismByImages(P,P,Concatenation(gN,gS),Concatenation(gN,List(gS,x->x^q))); end;
  psis:=List(gS,psi);
  if ForAny(psis,f->f=fail or not IsBijective(f)) then VFail("psi",label); return fail; fi;
  W:=ClosureGroup(R,psis);
  if Size(W)<>Size(R)*Index(S,Zs) then VFail("W order",label); fi;
  ZR:=Centre(R); CW:=Centralizer(W,R);
  nu:=NaturalHomomorphismByNormalSubgroup(W,R);
  # Output fixed-implementer property (claimed for every split input with alpha killing Z(Q)).
  FIout:=true; Dplus:=[]; kerPlus:=[];
  for q in AsList(S) do
    if ForAll(GeneratorsOfGroup(R), f->psi(q)*f=f*psi(q)) then Add(kerPlus,q); fi;
    if Image(nu,psi(q)) in Image(nu,CW) then
      Add(Dplus,q);
      c:=PreImagesRepresentative(RestrictedMapping(nu,CW),Image(nu,psi(q)));
      f0:=psi(q)*c^-1;
      if not f0 in R then VFail("implementer not in R",label); fi;
      if not ForAll(psis, s->s*f0=f0*s) then FIout:=false; fi;
    fi;
  od;
  if not ForAll(GeneratorsOfGroup(ZR), z->ForAll(psis, s->s*z=z*s)) then FIout:=false; fi;
  if not FIout then VFail("FIout",label); else VBump("FIout_ok"); fi;
  # (4): q in ker alpha+  <=>  R fixes s([q,Q]) pointwise
  ok4:=ForAll(AsList(S), q->(q in kerPlus) = ForAll(GeneratorsOfGroup(R),
         f->ForAll(gS, x->Image(f,Comm(q,x))=Comm(q,x))));
  if not ok4 then VFail("(4)",label); else VBump("eq4_ok"); fi;
  # double commutator at output: [[R,psi(S)],psi(S)] = 1
  if not IsTrivial(CommutatorSubgroup(CommutatorSubgroup(R,Subgroup(W,psis)),Subgroup(W,psis))) then
    VFail("double commutator",label); else VBump("dc_ok"); fi;
  # input fixed implementers and D
  CPN:=Centralizer(P,N);
  kerD:=ClosureGroup(N,CPN); D:=Filtered(AsList(S), x->x in kerD);
  FIin:=fixZN;
  for x in D do
    impl:=Filtered(AsList(N), n->n*x^-1 in CPN);
    if not ForAll(impl, n->ForAll(gS, s->n^s=n)) then FIin:=false; fi;
  od;
  D:=Subgroup(S,D);
  if not IsSubset(Dplus,kerPlus) then VFail("ker<=D+",label); fi;
  if FIin then
    VBump("FIin");
    if not IsSubset(kerPlus,AsList(D)) then VFail("(5) D<=ker",label); else VBump("eq5_ok"); fi;
    B:=CommutatorSubgroup(D,S);
    if not ForAll(GeneratorsOfGroup(R), f->ForAll(GeneratorsOfGroup(B), b->Image(f,b)=b)) then
      VFail("R fixes s(B)",label); fi;
  fi;
  # (6) under alpha killing Z(Q) and fixing Z(N)
  stab:=R;
  for x in GeneratorsOfGroup(Sd) do stab:=Stabilizer(stab,x,function(v,a) return Image(a,v); end); od;
  h:=Index(R,stab);
  if (h=1) <> (Length(kerPlus)=Size(S)) then VFail("h vs alpha+",label); fi;
  if fixZN then
    lhs:=VHomCount(CommutatorFactorGroup(S),C)*Index(N,C)*Index(S,D)*h;
    if Size(R) mod lhs <> 0 then VFail("(6)",[label,Size(R),lhs]); else VBump("eq6_ok"); fi;
  fi;
  # exponent lemma: exp Z(R) <= exp(Z(P) cap N)
  e:=Exponent(C); eR:=Exponent(ZR);
  if eR>e then VFail("exp",[label,eR,e]); else VBump("exp_ok"); fi;
  Om:=Filtered(AsList(C), c->c^p=One(P));
  fixed:=Filtered(Om, c->ForAll(GeneratorsOfGroup(R), a->Image(a,c)=c));
  f:=LogInt(Length(fixed),p); r:=VRank(C); rp:=VRank(ZR);
  if eR=e and e>m then
    VBump("eq7_applicable");
    if rp < d*f+1 then VFail("(7)",[label,rp,d,f]); else VBump("eq7_ok"); fi;
  fi;
  if Index(R,ZR) < h*p^(d*r-d*f) then VFail("(8)",[label,Index(R,ZR),h,d,r,f]); else VBump("eq8_ok"); fi;
  # descent when coordinates are "periodic-like": FIin and ker alpha = D
  if FIin and IsSubgroup(CPN,D) then
    B:=CommutatorSubgroup(D,S);
    if CommutatorSubgroup(ClosureGroup(Centre(N),D),P)<>B then VFail("[C_P(N),P]=s(B)",label); fi;
    if CommutatorSubgroup(CPN,P)<>B then VFail("[C_P(N),P]",label); fi;
    if not IsTrivial(B) then
      hom:=NaturalHomomorphismByNormalSubgroup(P,B);
      Pbar:=Image(hom); Nbar:=Image(hom,N);
      Rbar:=VRel(Pbar,Nbar)[2];
      if Size(Rbar)<>Size(R) then VFail("descent",[label,Size(R),Size(Rbar)]); else VBump("descent_ok"); fi;
    fi;
  fi;
  VBump("tested");
  return rec(R:=R, psi:=psi, h:=h, D:=Size(D), kerPlus:=Length(kerPlus), Dplus:=Length(Dplus),
             FIin:=FIin, nondirect:=Size(D)<Size(S), kerIsD:=IsSubgroup(CPN,D), Dset:=AsList(D));
end;

# Build the successor P+ = R : psi(S) as a pc group with N+, S+.
VSucc := function(P,N,S,res)
  local Ri,pcR,gR,gS,act,Pp,iPp,emb1,emb2;
  Ri:=IsomorphismPcGroup(res.R); pcR:=Image(Ri); gR:=Pcgs(pcR);
  gS:=MinimalGeneratingSet(S);
  act:=List(gS,q->
        GroupHomomorphismByImages(pcR,pcR,AsList(gR),List(gR,g->Image(Ri,res.psi(q)^-1*PreImagesRepresentative(Ri,g)*res.psi(q)))));
  act:=GroupHomomorphismByImages(S,Group(act),gS,act);
  if act=fail then Error("succ action"); fi;
  Pp:=SemidirectProduct(S,act,pcR); iPp:=IsomorphismPcGroup(Pp);
  emb1:=Embedding(Pp,1)*iPp;
  return [Image(iPp), Image(Embedding(Pp,2)*iPp), Image(emb1), emb1];
end;

# Run on (P,N,S), then on successors up to depth with order cap.
VChain := function(P,N,S,label,depth,cap)
  local res,nxt,k,toOrig,prevD,curD,prevFI;
  toOrig:=IdentityMapping(S); prevD:=[];
  for k in [0..depth] do
    res:=VTest(P,N,S,Concatenation(label,"/",String(k)));
    if res=fail then return; fi;
    if k>=1 then
      if not res.FIin then VFail("output FIin",[label,k]); else VBump("outFIin_ok"); fi;
      if res.kerIsD then VBump("outKerD_eq"); else VBump("outKerD_strict"); fi;
      curD:=Set(List(res.Dset,x->Image(toOrig,x)));
      if prevFI and not IsSubset(curD,prevD) then VFail("D monotone",[label,k]); else VBump("Dmono_ok"); fi;
    fi;
    if res.nondirect and Size(res.R)<=Size(N) then
      VBump("nondirect_nonincreasing");
      Print("NOTE nondirect nonincreasing ",label," level ",k," |N|=",Size(N)," |R|=",Size(res.R),"\n");
    fi;
    if k=depth or Size(res.R)*Size(S)>cap or not IsPGroup(res.R) then return; fi;
    nxt:=VSucc(P,N,S,res);
    prevD:=Set(List(res.Dset,x->Image(toOrig,x))); prevFI:=res.FIin;
    toOrig:=GroupHomomorphismByImages(nxt[3],Range(toOrig),MinimalGeneratingSet(nxt[3]),List(MinimalGeneratingSet(nxt[3]),x->Image(toOrig,PreImagesRepresentative(nxt[4],x))));
    P:=nxt[1]; N:=nxt[2]; S:=nxt[3];
    VBump(Concatenation("level",String(k+1)));
  od;
end;

VCovers := function(n, qsize, depth, cap, maxcomp)
  local i,P,Ns,N,comps,S,j,cnt;
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i);
    Ns:=Filtered(NormalSubgroups(P), N->Index(P,N)=qsize);
    for N in Ns do
      if IsAbelian(P/N) or NilpotencyClassOfGroup(P/N)<>2 then continue; fi;
      comps:=ComplementClassesRepresentatives(P,N);
      for j in [1..Minimum(maxcomp,Length(comps))] do
        S:=comps[j];
        VChain(P,N,S,Concatenation(String([n,i]),"#",String(j)),depth,cap);
      od;
    od;
  od;
end;
