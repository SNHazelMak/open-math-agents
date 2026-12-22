# P4_screen.g -- self-contained mechanical screen for the revised claim P4 (g15/P4_rev.md).
# Tests: (a) Moebius good-map count vs known P3 values and brute force on small cases;
# (b) inequality (3) |Aut I||Aut Z| <= |Aut P| * R on ALL nonabelian groups P of order 16..32;
# (c) recomputation of the order-512 search for m = 3..6 with F1, F2 and P2 (A1),
#     compared with the 18-pair list in P4_rev.md;
# (d) D8 sanity control;
# (e) P2 (A1) reduces the 42 pre-(A1) pairs to the 21 pairs of the revised claim;
# (f) the repaired count: on nonabelian groups of order 8,16,32 with exp(P/P') >= exp Z,
#     |T| >= |Hom(U',Z)|, while D16 x C4 is a counterexample to unqualified |T|=|Hom(P/P',Z)|.
SizeScreen([240,100]);;
fails:=[];;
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

# ---- (d) D8 control
if IdGroup(AutomorphismGroup(DihedralGroup(8)))<>[8,3] then Add(fails,"D8"); fi;

# ---- (a) known values (P3) and brute-force cross-checks
ctl:=[[32,9,[16],1],[64,67,[8],8],[64,69,[8],2],[128,75,[4],2],[128,611,[4],4],[32,2,[8,2],24]];;
for c in ctl do
  I:=SmallGroup(c[1],c[2]);
  if GoodCount(CoverData(I,AbelianInvariantsMultiplier(I)),c[3])<>c[4] then Add(fails,["ctl",c]); fi;
od;
nb:=0;;
for m in [3..5] do for i in [1..NrSmallGroups(2^m)] do
  I:=SmallGroup(2^m,i); if IsAbelian(I) then continue; fi;
  mul:=AbelianInvariantsMultiplier(I);
  for z in [[2],[4],[2,2],[8],[4,2]] do
    if HomCount(mul,z)>64 then continue; fi;
    nb:=nb+1;
    if GoodCount(CoverData(I,mul),z)<>GoodBrute(I,z) then Add(fails,["brute",m,i,z]); fi;
  od;
od; od;
Print("brute crosschecks ",nb,"\n");

# ---- (b) inequality (3) on actual groups
n3:=0;; slack:=[];;
for N in [16,32] do for i in [1..NrSmallGroups(N)] do
  P:=SmallGroup(N,i); if IsAbelian(P) then continue; fi;
  ZP:=Centre(P); z:=AbelianInvariants(ZP);
  I:=Image(NaturalHomomorphismByNormalSubgroup(P,ZP));
  I:=SmallGroup(IdGroup(I));
  R:=GoodCount(CoverData(I,AbelianInvariantsMultiplier(I)),z);
  aP:=Size(AutomorphismGroup(P));
  n3:=n3+1;
  if R<1 or Size(AutomorphismGroup(I))*Size(AutomorphismGroup(AbelianGroup(z)))>aP*R then
    Add(fails,["ineq3",N,i]);
  fi;
od; od;
Print("inequality (3) checked on ",n3," groups\n");

# ---- (c) order-512 search, m = 3..5, final filters
Filt:=function(m,i,z,w)
  # F1: cyclic Z (exp>=4) forces exp W >= 4 ; Davitt: m<=4 forces m+n=9 ; m=8 handled separately
  local n; n:=LogInt(Product(z),2);
  if Length(z)=1 and Maximum(w)<4 then return false; fi;
  if m<=4 and m+n<>9 then return false; fi;
  return true;
end;;
P4Srch:=function(QMAX,m)
  local Zl,i,I,w,zi,v,mul,ar,cd,z,n,e,uu,t0,hw,s,raw,R,surv;
  Zl:=ZList(QMAX-3); surv:=[];
  for i in [1..NrSmallGroups(2^m)] do
    I:=SmallGroup(2^m,i);
    if IsAbelian(I) then continue; fi;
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
      # P2 (A1): H2 and Z(I) <> 1 force |Hom(W,Z)| < |Z|*|Z(I)|. Class >= 3 gives Z(I) <> 1.
      if Product(zi)=1 or HomCount(w,z)>=Product(z)*Product(zi) then continue; fi;
      if mul=fail then mul:=AbelianInvariantsMultiplier(I); fi;
      if Maximum(Concatenation([1],mul))<Maximum(zi) then continue; fi;
      raw:=HomCount(mul,z);
      if ar=fail then ar:=Size(AutomorphismGroup(I)); fi;
      s:=ar*AutZSize(z);
      if s>=2^QMAX*raw then continue; fi;
      if cd=fail then cd:=CoverData(I,mul); fi;
      R:=GoodCount(cd,z);
      if s>2^QMAX*R then continue; fi;
      if Filt(m,i,z,w) then Add(surv,[2^m,i,z]); fi;
    od;
  od;
  return surv;
end;;
expected:=[[16,3,[8,4]],[16,3,[16,2]],[16,3,[32]],
  [32,2,[8,2]],[32,6,[16]],[32,9,[8,2]],[32,9,[16]],[32,24,[16]],
  [64,8,[8]],[64,18,[8]],[64,32,[8]],[64,34,[8]],[64,35,[8]],
  [64,67,[8]],[64,90,[8]],[64,91,[8]],[64,99,[8]],[64,123,[8]]];;
got:=Concatenation(List([3..6],m->P4Srch(9,m)));;
Print("m=3..6 survivors ",got,"\n");
if Set(got)<>Set(expected) then Add(fails,["survivors",got]); fi;

# control: QMAX=8 must reproduce P3 (no cyclic-Z survivor at m=5 after F1)
g8:=Filtered(P4Srch(8,5),x->Length(x[3])=1 and LogInt(x[1]*Product(x[3]),2)>=9);;
if g8<>[] then Add(fails,["P3repro",g8]); fi;

# ---- (e) P2 (A1) on the 42 pairs that survived F1/F2 before (A1)
preA1:=[
  [16,[[3,[8,4]],[3,[16,2]],[3,[32]]]],
  [32,[[2,[8,2]],[6,[16]],[9,[8,2]],[9,[16]],[24,[16]]]],
  [64,Concatenation(List([8,12,21,38],i->[i,[4,2]]),
                    List([8,18,32,34,35,67,90,91,99,123],i->[i,[8]]))],
  [128,Concatenation([[2,[4,2]]],List([65,71,75,122,123,125,134,136,140,141,144,
                    522,544,630,631,696,850,856,858],i->[i,[4]]))]
];;
wantA1:=[
  [16,[[3,[8,4]],[3,[16,2]],[3,[32]]]],
  [32,[[2,[8,2]],[6,[16]],[9,[8,2]],[9,[16]],[24,[16]]]],
  [64,List([8,18,32,34,35,67,90,91,99,123],i->[i,[8]])],
  [128,[[2,[4,2]],[65,[4]],[75,[4]]]]
];;
for ei in [1..4] do
  left:=[];
  for pair in preA1[ei][2] do
    G:=SmallGroup(preA1[ei][1],pair[1]);
    h:=Product(AbelianInvariants(G),x->Product(pair[2],y->Gcd(x,y)));
    if h<Product(pair[2])*Size(Centre(G)) then Add(left,pair); fi;
  od;
  if Set(left)<>Set(wantA1[ei][2]) then Add(fails,["A1",preA1[ei][1],left]); fi;
od;
Print("A1 pruning checked\n");

# ---- (f) repaired lower bound |T| >= |Hom(U',Z)|; identity can fail
TSize:=function(P)
  local Z,A,gens;
  Z:=Centre(P); A:=AutomorphismGroup(P); gens:=GeneratorsOfGroup(P);
  return Number(AsList(A),a->ForAll(gens,g->g^-1*Image(a,g) in Z));
end;;
RaisedHom:=function(P)
  local Z,z,ez,I,w,uu;
  Z:=Centre(P); z:=AbelianInvariants(Z); ez:=Maximum(z);
  I:=FactorGroup(P,Z);
  w:=Reversed(SortedList(AbelianInvariants(I)));
  uu:=ShallowCopy(w); uu[1]:=Maximum(uu[1],ez);
  return HomCount(uu,z);
end;;
nbnd:=0;;
for N in [8,16,32] do for i in [1..NrSmallGroups(N)] do
  P:=SmallGroup(N,i); if IsAbelian(P) then continue; fi;
  if Maximum(AbelianInvariants(P))<Maximum(AbelianInvariants(Centre(P))) then continue; fi;
  nbnd:=nbnd+1;
  if TSize(P)<RaisedHom(P) then Add(fails,["Tbound",N,i]); fi;
od; od;
Print("T lower bound checked on ",nbnd," groups\n");
P:=DirectProduct(DihedralGroup(16),CyclicGroup(4));
tP:=TSize(P); homP:=HomCount(AbelianInvariants(P),AbelianInvariants(Centre(P)));
Print("D16xC4 |Aut| ",Size(AutomorphismGroup(P))," |T| ",tP," |Hom(U,Z)| ",homP,
      " raised ",RaisedHom(P),"\n");
if Size(AutomorphismGroup(P))<>512 or tP<>64 or homP<>128 or tP<RaisedHom(P) then
  Add(fails,["counterex",Size(AutomorphismGroup(P)),tP,homP]);
fi;

if fails=[] then Print("SCREEN PASS\n"); else Print("SCREEN FAIL ",fails,"\n"); fi;
QUIT;
