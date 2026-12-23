Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
# Theorem Lop (graded version), p odd.  P' <= B <= Z(P); B = prod_v B_v (v in Z/(p-1)), realised here as
# B_v = <bs[k] : v_k = v> for an independent generating set bs of B; x_1..x_r lifts of an independent
# generating set of P/B, e_i = ord(x_i B); weights w_i.  Hypotheses:
#   (i) x_i^(e_i) in B_(w_i);  (ii) [x_i,x_j] in B_(w_i+w_j);  (iii) weights not all 0.
# Conclusion: tau: x_i -> x_i^(t^w_i), b in B_v -> b^(t^v)  (t of order p-1 mod exp P) is a nontrivial
# automorphism of order dividing p-1.
Reset(GlobalMersenneTwister,27861);
IsPPow := function(n,p) return n=1 or (n mod p=0 and Set(Factors(n))=[p]); end;

# returns [number of hypothesis instances, number nontrivial, failures]
GradedInstances := function(P,B,p,nlifts,maxt)
  local nat,Q,qs,bs,r,s,N,t,nl,xs,tups,tup,w,v,Bw,ok,imgs,hom,nh,nnz,nf,k,c;
  nh:=0; nnz:=0; nf:=0;
  nat:=NaturalHomomorphismByNormalSubgroup(P,B); Q:=Image(nat);
  qs:=IndependentGeneratorsOfAbelianGroup(Q); bs:=IndependentGeneratorsOfAbelianGroup(B);
  r:=Length(qs); s:=Length(bs);
  N:=Exponent(P); t:=PowerModInt(PrimitiveRootMod(N),N/p,N);
  if OrderMod(t,N)<>p-1 then Error("t"); fi;
  for nl in [1..nlifts] do
    xs:=List(qs,q->PreImagesRepresentative(nat,q));
    if nl>1 then xs:=List(xs,x->x*Random(B)); fi;
    if (p-1)^(r+s)<=maxt then tups:=Tuples([0..p-2],r+s);
    else tups:=List([1..maxt],k->List([1..r+s],j->Random([0..p-2]))); fi;
    for tup in tups do
      w:=tup{[1..r]}; v:=tup{[r+1..r+s]};
      Bw:=List([0..p-2],c->Subgroup(B,bs{Filtered([1..s],k->v[k]=c)}));
      ok:=ForAll([1..r],k->xs[k]^Order(qs[k]) in Bw[(w[k] mod (p-1))+1]) and
          ForAll(Combinations([1..r],2),c->Comm(xs[c[1]],xs[c[2]]) in Bw[((w[c[1]]+w[c[2]]) mod (p-1))+1]);
      if not ok then continue; fi;
      nh:=nh+1;
      if ForAll(tup,x->x=0) then continue; fi;
      imgs:=Concatenation(List([1..r],k->xs[k]^(t^w[k])),List([1..s],k->bs[k]^(t^v[k])));
      hom:=GroupHomomorphismByImages(P,P,Concatenation(xs,bs),imgs);
      if hom=fail or not IsBijective(hom) then nf:=nf+1; Print("FAILHOM ",IdGroup(P),tup,"\n"); continue; fi;
      if not IsOne(hom^(p-1)) or IsOne(hom) then nf:=nf+1; Print("FAILORD ",IdGroup(P),tup,"\n"); continue; fi;
      nnz:=nnz+1;
    od;
  od;
  return [nh,nnz,nf];
end;

Run7 := function(p,n,range,nlifts,maxt)
  local i,P,Bs,B,res,ngrp,ninst,nnz,nfail,nexpl,nunexpl,naut,nbad,found;
  ngrp:=0; ninst:=0; nnz:=0; nfail:=0; nexpl:=0; nunexpl:=0; naut:=0; nbad:=0;
  for i in range do
    P:=SmallGroup(p^n,i);
    if IsAbelian(P) or NilpotencyClassOfGroup(P)>2 then continue; fi;
    ngrp:=ngrp+1;
    Bs:=[DerivedSubgroup(P)]; if Centre(P)<>Bs[1] then Add(Bs,Centre(P)); fi;
    found:=false;
    for B in Bs do
      res:=GradedInstances(P,B,p,nlifts,maxt);
      ninst:=ninst+res[1]; nnz:=nnz+res[2]; nfail:=nfail+res[3];
      if res[2]>0 then found:=true; fi;
    od;
    if found then nexpl:=nexpl+1; else nunexpl:=nunexpl+1; fi;
    if IsPPow(AutomorphismGroupPGroup(P).size,p) then
      naut:=naut+1;
      if found then nbad:=nbad+1; Print("CONTRADICTION ",[p^n,i],"\n");
      else Print("AUTPGROUP class2 ",[p^n,i]," no graded instance (as predicted)\n"); fi;
    elif not found then Print("UNEXPLAINED (Aut not p-group, no graded instance found) ",[p^n,i],"\n");
    fi;
  od;
  Print("RUN7 ",p^n," nonabelian class2 ",ngrp," instances ",ninst," nontrivial tau verified ",nnz," failures ",nfail,
        " groups with nontrivial graded instance ",nexpl," without ",nunexpl," Aut p-group ",naut," contradictions ",nbad,"\n");
end;
