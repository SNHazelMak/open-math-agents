# O8 core: central-quotient (Schur cover) search for an edge P -> A = Aut P of an
# odd-p nonconstant periodic p-group Aut-orbit, with |A| = p^Q (Q = 8 for the claim).
# Filters (each justified in O8_gen.md):
#  (F0) I = P/Z nonabelian, |I| = p^m, 3 <= m <= Q-1 ; Z abelian, |Z| = p^n, exp Z >= p^2,
#       m + n >= Q  (strict drop: m+n > Q ; constant orders: n = o = Q-m)
#  (F1) t0 = log_p|Hom(U',Z)| (U' = W with top factor raised to exp Z) ;  v + t0 <= Q
#  (F2) Z(I) embeds termwise in Hom(W,Z)
#  (F3) P2 (A1): h < n + u,  h = log_p|Hom(W,Z)|
#  (F4) m = Q-1 (o = 1): exp W >= exp Z
#  (F5) exp M(I) >= exp Z(I)
#  (F6) raw : |Aut I||Aut Z| <  p^Q |Hom(M(I),Z)|
#  (F7) exact: |Aut I||Aut Z| <= p^Q R, R = #good chi : M(I) -> Z (Moebius inversion over
#       subspaces of Omega_1 Z(I)).
LoadPackage("autpgrp");;
SizeScreen([240,100]);;
CosetTableDefaultMaxLimit:=2^28;;

HomCount:=function(a,z) return Product(a,x->Product(z,y->Gcd(x,y))); end;;

Embeds:=function(h,g)
  h:=Reversed(SortedList(Filtered(h,x->x>1)));
  g:=Reversed(SortedList(Filtered(g,x->x>1)));
  if Length(h)>Length(g) then return false; fi;
  return ForAll([1..Length(h)],j->h[j]<=g[j]);
end;;

ZListP:=function(p,nmax)
  local l,n,pa;
  l:=[];
  for n in [2..nmax] do
    for pa in Partitions(n) do
      if pa[1]>=2 then Add(l,List(pa,x->p^x)); fi;
    od;
  od;
  return l;
end;;

AutZCache:=[];;
AutZSize:=function(z)
  local q,s;
  q:=Position(List(AutZCache,x->x[1]),z);
  if q<>fail then return AutZCache[q][2]; fi;
  s:=Size(AutomorphismGroup(AbelianGroup(z)));
  Add(AutZCache,[z,s]);
  return s;
end;;

CoverDataP:=function(p,I,mult)
  local ep,C,K,gens,ords,O,bas,rows,b,bt,g,vecs;
  ep:=EpimorphismSchurCover(I);
  C:=Source(ep); K:=Kernel(ep);
  if Size(K)<>Product(mult) or not IsSubgroup(Centre(C),K)
     or not IsSubgroup(DerivedSubgroup(C),K) then Error("cover"); fi;
  if Size(K)=1 then gens:=[]; ords:=[]; else
    gens:=IndependentGeneratorsOfAbelianGroup(K);
    ords:=List(gens,Order);
  fi;
  O:=Omega(Centre(I),p,1);
  bas:=Pcgs(O);
  if Length(bas)<>LogInt(Size(O),p) then Error("omega basis"); fi;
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

QuotInv:=function(ords,extra)
  local s,mat,snf,d;
  s:=Length(ords);
  if s=0 then return []; fi;
  mat:=Concatenation(List([1..s],i->List([1..s],j->0)),extra);
  for d in [1..s] do mat[d][d]:=ords[d]; od;
  snf:=SmithNormalFormIntegerMat(mat);
  return Filtered(List([1..s],i->snf[i][i]),x->x<>1);
end;;

# number of chi in Hom(K,Z) such that b -> (chi([b~,g]))_g is injective on Omega_1 Z(I)
GoodCountP:=function(p,cd,z)
  local ords,rows,k,V,R,E,B,j,extra,c,gi,vec,i;
  ords:=cd[1]; rows:=cd[2]; k:=cd[3];
  V:=GF(p)^k; R:=0;
  for E in Subspaces(V) do
    B:=BasisVectors(Basis(E)); j:=Length(B);
    extra:=[];
    for c in B do
      c:=List(c,IntFFE);
      for gi in [1..Length(rows[1])] do
        vec:=List([1..Length(ords)],x->0);
        for i in [1..k] do vec:=vec+c[i]*rows[i][gi]; od;
        Add(extra,vec);
      od;
    od;
    R:=R+(-1)^j*p^(j*(j-1)/2)*HomCount(QuotInv(ords,extra),z);
  od;
  return R;
end;;

# brute-force good count (cross-check)
GoodBruteP:=function(p,I,z)
  local ep,C,K,gens,values,rows,imgs,chi,q,Z;
  Z:=AbelianGroup(z);
  ep:=EpimorphismSchurCover(I); C:=Source(ep); K:=Kernel(ep);
  rows:=List(Filtered(AsList(Centre(I)),x->Order(x)=p),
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

# stats: [nonabelian, pass F0-F4, pass F5, pass F6, survivors F7]
O8Search:=function(p,Q,m,range,verbose)
  local Zl,stats,i,I,w,zi,u,v,mul,ar,cd,z,n,uu,t0,h,hw,s,raw,R,surv,res,zif;
  Zl:=ZListP(p,Q-2);
  stats:=[0,0,0,0,0]; surv:=[];
  for i in range do
    I:=SmallGroup(p^m,i);
    if IsAbelian(I) then continue; fi;
    stats[1]:=stats[1]+1;
    w:=Reversed(SortedList(AbelianInvariants(I)));
    zi:=AbelianInvariants(Centre(I));
    u:=LogInt(Product(zi),p);
    v:=m-u;
    mul:=fail; ar:=fail; cd:=fail; zif:=fail;
    if i mod 25=0 then Print("PROGRESS ",[p^m,i],"\n"); fi;
    for z in Zl do
      n:=LogInt(Product(z),p);
      if m+n<Q then continue; fi;
      uu:=ShallowCopy(w); uu[1]:=Maximum(uu[1],z[1]);
      t0:=LogInt(HomCount(uu,z),p);
      if v+t0>Q then continue; fi;
      hw:=Concatenation(List(w,x->List(z,y->Gcd(x,y))));
      if not Embeds(zi,hw) then continue; fi;
      h:=LogInt(HomCount(w,z),p);
      if h>=n+u then continue; fi;
      if m=Q-1 then
        if w[1]<z[1] then continue; fi;                       # (F4) = (N1)
        if not h in [u,u+1] then continue; fi;               # (F8a)
        if h=u and SortedList(zi)<>SortedList(Filtered(hw,x->x>1)) then continue; fi;  # (N2b)
        if h=u+1 then                                         # (N2a)
          if zif=fail then zif:=Exponent(Intersection(Centre(I),FrattiniSubgroup(I))); fi;
          if zif<z[1] then continue; fi;
        fi;
      fi;
      stats[2]:=stats[2]+1;
      if mul=fail then mul:=AbelianInvariantsMultiplier(I); fi;
      if Maximum(Concatenation([1],mul))<Maximum(Concatenation([1],zi)) then continue; fi;
      stats[3]:=stats[3]+1;
      raw:=HomCount(mul,z);
      if ar=fail then ar:=Size(AutomorphismGroup(I)); fi;
      s:=ar*AutZSize(z);
      if s>=p^Q*raw then continue; fi;
      stats[4]:=stats[4]+1;
      if cd=fail then
        res:=CALL_WITH_CATCH(CoverDataP,[p,I,mul]);
        if res[1]<>true then Print("UNDECIDED ",[m,i,z],"\n"); Add(surv,[p^m,i,z,"undecided"]); continue; fi;
        cd:=res[2];
      fi;
      R:=GoodCountP(p,cd,z);
      Print("MAPS ",[p^m,i,z,w,zi,v,t0,h,ar,s,mul,R],"\n");
      if s>p^Q*R then continue; fi;
      stats[5]:=stats[5]+1;
      Add(surv,[p^m,i,z,R,s,v,t0,w,zi,mul]);
      Print("SURVIVOR ",[p^m,i,z,R,s,v,t0,w,zi,mul],"\n");
    od;
  od;
  Print("SUMMARY p=",p," Q=",Q," m=",m," ids ",range[1],"..",range[Length(range)],
        " nonabelian ",stats[1]," cheap-pairs ",stats[2]," mult-exp ",stats[3],
        " raw ",stats[4]," survivors ",stats[5],"\n");
  return [stats,surv];
end;;
