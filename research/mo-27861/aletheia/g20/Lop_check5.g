Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
# Theorem G check (weighted gradings of class<=2 p-groups, p odd), with B = Z(P).
Reset(GlobalMersenneTwister,20);
TestG := function(p,n)
  local i,P,B,nat,Q,qs,bs,lifts,xs,r,s,tups,tup,w,v,Bw,ok,N,t,imgs,hom,k,j,nhyp,nnz,nfail,ngrp,nlift,id;
  nhyp:=0; nnz:=0; nfail:=0; ngrp:=0;
  for i in [1..NrSmallGroups(p^n)] do
    P:=SmallGroup(p^n,i);
    if NilpotencyClassOfGroup(P)>2 or IsAbelian(P) then continue; fi;
    ngrp:=ngrp+1;
    B:=Centre(P); nat:=NaturalHomomorphismByNormalSubgroup(P,B); Q:=Image(nat);
    qs:=IndependentGeneratorsOfAbelianGroup(Q); bs:=IndependentGeneratorsOfAbelianGroup(B);
    r:=Length(qs); s:=Length(bs);
    N:=Exponent(P); t:=PowerModInt(PrimitiveRootMod(N),N/p,N);
    for nlift in [1..2] do
      xs:=List(qs,q->PreImagesRepresentative(nat,q));
      if nlift=2 then xs:=List(xs,x->x*Random(B)); fi;
      if (p-1)^(r+s)<=729 then tups:=Tuples([0..p-2],r+s);
      else tups:=List([1..729],k->List([1..r+s],j->Random([0..p-2]))); fi;
      for tup in tups do
        w:=tup{[1..r]}; v:=tup{[r+1..r+s]};
        Bw:=List([0..p-2],c->Subgroup(B,bs{Filtered([1..s],k->v[k]=c)}));
        ok:=ForAll([1..r],k->xs[k]^Order(qs[k]) in Bw[(w[k] mod (p-1))+1]) and
            ForAll(Combinations([1..r],2),c->Comm(xs[c[1]],xs[c[2]]) in Bw[((w[c[1]]+w[c[2]]) mod (p-1))+1]);
        if not ok then continue; fi;
        nhyp:=nhyp+1;
        imgs:=Concatenation(List([1..r],k->xs[k]^(t^w[k])),List([1..s],k->bs[k]^(t^v[k])));
        hom:=GroupHomomorphismByImages(P,P,Concatenation(xs,bs),imgs);
        if hom=fail or not IsBijective(hom) then nfail:=nfail+1; Print("FAILHOM ",[p^n,i],tup,"\n"); continue; fi;
        if not IsOne(hom^(p-1)) then nfail:=nfail+1; Print("FAILORD ",[p^n,i],tup,"\n"); continue; fi;
        if IsOne(hom) <> ForAll(tup,x->x=0) then nfail:=nfail+1; Print("FAILTRIV ",[p^n,i],tup,"\n"); continue; fi;
        if not IsOne(hom) then nnz:=nnz+1; fi;
      od;
    od;
  od;
  Print("TESTG ",p^n," nonabelian class2 groups ",ngrp," hypothesis instances ",nhyp," nontrivial ",nnz," failures ",nfail,"\n");
end;
for n in [3..6] do TestG(3,n); od;
for n in [3..5] do TestG(5,n); od;
for n in [3..4] do TestG(7,n); od;
QUIT_GAP(0);
