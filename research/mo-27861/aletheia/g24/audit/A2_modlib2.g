# A2 audit: module-level test of Lp5b section 4 (4) => freeness, and section 5 fixed count.
# Statement tested: W finite p-group, T <= Z(W) of order p, M a kW-module (column vectors,
# left action) with T acting trivially, r = dim M^W.  If dim Z^1(W,M) = dim M (this is (4),
# equivalently dim H^1(W,M)=r), then for every order-p subgroup H=<w> of W with H<>T:
#  (i) M is free over kH;
#  (ii) dim { d in Z^1(W,M) : d(w) in M^W } = dim M / p + r.
Read("../../screenlib.g");;
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;

A2Counts:=[0,0,0,0,0];;  # [triples, equality, equality lines checked, off-eq nonfree lines, Z1>n]

A2FoxRow:=function(letters,mats,n,ngens,k)
  local g,blocks,i,I,res,j;
  I:=IdentityMat(n,k);
  g:=I; blocks:=List([1..ngens],j->0*I);
  for i in letters do
    if i>0 then blocks[i]:=blocks[i]+g; g:=g*mats[i];
    else g:=g*mats[-i]^-1; blocks[-i]:=blocks[-i]-g; fi;
  od;
  res:=List([1..n],t->Concatenation(List([1..ngens],j->blocks[j][t])));
  return res;
end;;

A2PcImage:=function(pc,imgs,v,I)
  local e,x,l;
  e:=ExponentsOfPcElement(pc,v); x:=I;
  for l in [1..Length(e)] do if e[l]<>0 then x:=x*imgs[l]^e[l]; fi; od;
  return x;
end;;
A2AllHoms:=function(V,U,p,I)
  local pc,m,els,res,rec1,imgs;
  pc:=Pcgs(V); m:=Length(pc); els:=AsList(U); res:=[];
  imgs:=List([1..m],i->I);
  rec1:=function(i)
    local x,tgt,ok,j;
    if i=0 then Add(res,ShallowCopy(imgs)); return; fi;
    tgt:=A2PcImage(pc,imgs,pc[i]^p,I);
    for x in els do
      if x^p<>tgt then continue; fi;
      ok:=true;
      for j in [i+1..m] do
        if x^-1*imgs[j]*x<>A2PcImage(pc,imgs,pc[j]^pc[i],I) then ok:=false; break; fi;
      od;
      if ok then imgs[i]:=x; rec1(i-1); imgs[i]:=I; fi;
    od;
  end;
  rec1(m);
  return res;
end;;
A2Test:=function(W,p,nmax)
  local k,iso,F,fgens,gens,rels,ngens,Ts,T,phi,V,n,U,homs,rho,mats,I,E,z1,fix,r,Hs,H,w,X,free,Ew,rows,Wg,v,cnt;
  k:=GF(p);
  iso:=IsomorphismFpGroupByGenerators(W,Pcgs(W));
  F:=Range(iso); fgens:=GeneratorsOfGroup(F); gens:=List(Pcgs(W)); ngens:=Length(gens);
  rels:=List(RelatorsOfFpGroup(F),LetterRepAssocWord);
  Ts:=Filtered(AllSubgroups(Omega(Centre(W),p,1)),T->Size(T)=p);
  Hs:=[]; for v in Filtered(Elements(W),x->Order(x)=p) do if not ForAny(Hs,H->v in H) then Add(Hs,Group(v)); fi; od;
  for T in Ts do
    phi:=NaturalHomomorphismByNormalSubgroup(W,T); V:=Image(phi);
    for n in [2..nmax] do
      I:=IdentityMat(n,k);
      U:=SylowSubgroup(GL(n,p),p);
      homs:=A2AllHoms(V,U,p,I);
      for rho in homs do
        mats:=List(gens,g->A2PcImage(Pcgs(V),rho,Image(phi,g),I));
        A2Counts[1]:=A2Counts[1]+1;
        E:=Concatenation(List(rels,rl->A2FoxRow(rl,mats,n,ngens,k)));
        z1:=n*ngens-RankMat(E);
        r:=n-RankMat(Concatenation(List(mats,m->m-I)));
        if z1<n then ScreenFail("Z1 below n"); fi;
        if z1>n then A2Counts[5]:=A2Counts[5]+1; fi;
        if z1=n then A2Counts[2]:=A2Counts[2]+1; fi;
        for H in Hs do
          if H=T then continue; fi;
          w:=First(GeneratorsOfGroup(H),x->Order(x)=p);
          X:=A2PcImage(Pcgs(V),rho,Image(phi,w),I);
          free:=(n mod p=0) and RankMat((X-I)^(p-1))=n/p;
          if z1=n then
            A2Counts[3]:=A2Counts[3]+1;
            if not free then Print("COUNTEREXAMPLE free ",IdGroup(W)," ",n," ",mats,"\n"); ScreenFail("not free"); fi;
            Ew:=A2FoxRow(LetterRepAssocWord(UnderlyingElement(Image(iso,w))),mats,n,ngens,k);
            rows:=Concatenation(E,Concatenation(List(mats,m->(m-I)*Ew)));
            fix:=n*ngens-RankMat(rows);
            if fix<>n/p+r then Print("COUNTEREXAMPLE fix ",IdGroup(W)," ",n," ",fix," ",n/p+r,"\n"); ScreenFail("fixed count"); fi;
          elif not free then A2Counts[4]:=A2Counts[4]+1; fi;
        od;
      od;
    od;
  od;
end;;
