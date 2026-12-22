# P4 core: central-quotient (Schur cover) search for a 2-group cycle edge P -> A, |A| = 2^QMAX.
# Filters (justified in P4_gen.md):
#   I = P/Z nonabelian of order 2^m, 3 <= m <= QMAX-1;  Z abelian, exp Z >= 4, m+n >= QMAX;
#   t0 = log2|Hom(U',Z)| with U' = W (=I^ab) with top factor raised to exp Z;  v + t0 <= QMAX;
#   Z(I) embeds in Hom(W,Z);  exp M(I) >= exp Z(I);
#   raw:  |Aut I||Aut Z| <  2^QMAX |Hom(M(I),Z)|;
#   exact: |Aut I||Aut Z| <= 2^QMAX R  (R = number of good maps, counted by Moebius inversion).
SizeScreen([240,100]);;

HomCount:=function(a,z) return Product(a,x->Product(z,y->Gcd(x,y))); end;;

# termwise embedding of abelian p-groups given by invariant lists
Embeds:=function(h,g)
  h:=Reversed(SortedList(Filtered(h,x->x>1)));
  g:=Reversed(SortedList(Filtered(g,x->x>1)));
  if Length(h)>Length(g) then return false; fi;
  return ForAll([1..Length(h)],j->h[j]<=g[j]);
end;;

ZList:=function(nmax)
  local l,n,pa;
  l:=[];
  for n in [2..nmax] do
    for pa in Partitions(n) do
      if pa[1]>=2 then Add(l,List(pa,x->2^x)); fi;
    od;
  od;
  return l;
end;;

AutZCache:=[];;
AutZSize:=function(z)
  local p,s;
  p:=Position(List(AutZCache,x->x[1]),z);
  if p<>fail then return AutZCache[p][2]; fi;
  s:=Size(AutomorphismGroup(AbelianGroup(z)));
  Add(AutZCache,[z,s]);
  return s;
end;;

# Cover data for I: [K-orders, rowvectors-per-basis-element-of-Omega1 Z(I), k]
CoverData:=function(I,mult)
  local ep,C,K,gens,ords,O,bas,rows,b,bt,g,vecs;
  ep:=EpimorphismSchurCover(I);
  C:=Source(ep); K:=Kernel(ep);
  if Size(K)<>Product(mult) or not IsSubgroup(Centre(C),K)
     or not IsSubgroup(DerivedSubgroup(C),K) then Error("cover"); fi;
  if Size(K)=1 then gens:=[]; ords:=[]; else
    gens:=IndependentGeneratorsOfAbelianGroup(K);
    ords:=List(gens,Order);
  fi;
  O:=Omega(Centre(I),2,1);
  bas:=Pcgs(O);
  rows:=[];
  for b in bas do
    bt:=PreImagesRepresentative(ep,b);
    vecs:=[];
    for g in GeneratorsOfGroup(C) do
      if Size(K)=1 then Add(vecs,[]); else
        Add(vecs,IndependentGeneratorExponents(K,Comm(bt,g)));
      fi;
    od;
    Add(rows,vecs);
  od;
  return [ords,rows,Length(bas)];
end;;

# invariants of Z^s / <diag(ords), extra rows>
QuotInv:=function(ords,extra)
  local s,mat,snf,d;
  s:=Length(ords);
  if s=0 then return []; fi;
  mat:=Concatenation(List([1..s],i->List([1..s],j->0)),extra);
  for d in [1..s] do mat[d][d]:=ords[d]; od;
  snf:=SmithNormalFormIntegerMat(mat);
  return Filtered(List([1..s],i->snf[i][i]),x->x<>1);
end;;

# R = #{chi in Hom(K,Z): b -> chi([b~,.]) injective on Omega1 Z(I)} via Moebius over subspaces
GoodCount:=function(cd,z)
  local ords,rows,k,V,R,E,B,j,extra,c,gi,vec,i;
  ords:=cd[1]; rows:=cd[2]; k:=cd[3];
  V:=GF(2)^k; R:=0;
  for E in Subspaces(V) do
    B:=BasisVectors(Basis(E)); j:=Length(B);
    extra:=[];
    for c in B do
      c:=List(c,IntFFE);
      for gi in [1..Length(rows[1])] do
        vec:=List([1..Length(ords)],x->0);
        for i in [1..k] do if c[i]=1 then vec:=vec+rows[i][gi]; fi; od;
        Add(extra,vec);
      od;
    od;
    R:=R+(-1)^j*2^(j*(j-1)/2)*HomCount(QuotInv(ords,extra),z);
  od;
  return R;
end;;

# brute-force good count (for cross-checks)
GoodBrute:=function(I,z)
  local ep,C,K,gens,values,rows,imgs,chi,q,Z;
  Z:=AbelianGroup(z);
  ep:=EpimorphismSchurCover(I); C:=Source(ep); K:=Kernel(ep);
  rows:=List(Filtered(AsList(Centre(I)),x->Order(x)=2),
             x->List(GeneratorsOfGroup(C),y->Comm(PreImagesRepresentative(ep,x),y)));
  if Size(K)=1 then
    if ForAll(rows,r->ForAny(r,k->not IsOne(k))) then return 1; else return 0; fi;
  fi;
  gens:=IndependentGeneratorsOfAbelianGroup(K);
  values:=List(gens,x->Filtered(AsList(Z),y->Order(x) mod Order(y)=0));
  q:=0;
  for imgs in Cartesian(values) do
    chi:=GroupHomomorphismByImagesNC(K,Z,gens,imgs);
    if ForAll(rows,r->ForAny(r,k->not IsOne(Image(chi,k)))) then q:=q+1; fi;
  od;
  return q;
end;;

# Run the search on SmallGroup(2^m, i), i in range; returns stats, prints survivors.
P4Search:=function(QMAX,m,range,verbose)
  local Zl,stats,i,I,w,zi,v,mul,ar,cd,z,n,e,uu,t0,hw,s,raw,R,surv;
  Zl:=ZList(QMAX-3);
  stats:=[0,0,0,0,0]; surv:=[];
  for i in range do
    I:=SmallGroup(2^m,i);
    if IsAbelian(I) then continue; fi;
    stats[1]:=stats[1]+1;
    w:=Reversed(SortedList(AbelianInvariants(I)));
    zi:=AbelianInvariants(Centre(I));
    v:=m-LogInt(Product(zi),2);
    mul:=fail; ar:=fail; cd:=fail;
    for z in Zl do
      n:=LogInt(Product(z),2); e:=z[1];
      if m+n<QMAX then continue; fi;
      uu:=ShallowCopy(w); uu[1]:=Maximum(uu[1],e);
      t0:=LogInt(HomCount(uu,z),2);
      if v+t0>QMAX then continue; fi;
      hw:=Concatenation(List(w,x->List(z,y->Gcd(x,y))));
      if not Embeds(zi,hw) then continue; fi;
      stats[2]:=stats[2]+1;
      if mul=fail then mul:=AbelianInvariantsMultiplier(I); fi;
      if Maximum(Concatenation([1],mul))<Maximum(zi) then continue; fi;
      stats[3]:=stats[3]+1;
      raw:=HomCount(mul,z);
      if ar=fail then ar:=Size(AutomorphismGroup(I)); fi;
      s:=ar*AutZSize(z);
      if s>=2^QMAX*raw then continue; fi;
      stats[4]:=stats[4]+1;
      if cd=fail then cd:=CoverData(I,mul); fi;
      R:=GoodCount(cd,z);
      if verbose then Print("maps ",[m,i,z,w,zi,v,t0,ar,mul,R],"\n"); fi;
      if s>2^QMAX*R then continue; fi;
      stats[5]:=stats[5]+1;
      Add(surv,[2^m,i,z,R,s,v,t0,w,zi,mul]);
      Print("SURVIVOR ",[2^m,i,z,R,s,v,t0,w,zi,mul],"\n");
    od;
  od;
  return [stats,surv];
end;;
