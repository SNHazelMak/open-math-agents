# Independent P4 checks. No generator scripts or stored survivor data as input.
SizeScreen([240,100]);;
CountHomV:=function(a,b)
  return Product(a,x->Product(b,y->Minimum(x,y)));
end;;
LowerV:=function(w,z)
  local b;
  b:=ShallowCopy(w); Remove(b,Position(b,Maximum(b)));
  return Product(z)*CountHomV(b,z);
end;;

CheckInputsV:=function()
local HH,ZZ,AA,tt,cnt,equal,n,i,H,z,Q,w,lower,a;
# Compute T by testing the images of generators; no Hom formula for T assumed.
HH:=DirectProduct(DihedralGroup(16),CyclicGroup(4));;
ZZ:=Centre(HH);; AA:=AutomorphismGroup(HH);;
tt:=Number(AsList(AA),a->ForAll(GeneratorsOfGroup(HH),x->x^-1*Image(a,x) in ZZ));;
Print("D16 x C4: |Aut|, |T|, |Hom(U,Z)| = ",
  [Size(AA),tt,CountHomV(AbelianInvariants(HH),AbelianInvariants(ZZ))],"\n");
cnt:=0;; equal:=0;;
for n in [8,16,32,64] do
  for i in [1..NrSmallGroups(n)] do
    H:=SmallGroup(n,i);
    if IsAbelian(H) then continue; fi;
    z:=AbelianInvariants(Centre(H));
    if Maximum(AbelianInvariants(H))<Maximum(z) then continue; fi;
    Q:=H/Centre(H); w:=AbelianInvariants(Q);
    lower:=Index(Q,Centre(Q))*LowerV(w,z);
    a:=Size(AutomorphismGroup(H));
    cnt:=cnt+1;
    if lower>a then Error("counterexample to lower bound ",n," ",i); fi;
    if lower=a then equal:=equal+1; fi;
  od;
od;
Print("v+t0 checked at ",cnt," inputs (",equal," sharp)\n");
end;;

# Brute force on restrictions to the involutions of K. The number of lifts
# of any admissible restriction is the same by the homomorphism theorem.
TestRowsV:=function(Q)
  local pi,K,kg,C,rows,b,g,v,s,ord,lifts;
  pi:=EpimorphismSchurCover(Q);
  K:=Kernel(pi); C:=Source(pi);
  if Size(K)=1 then return [[],[]]; fi;
  kg:=IndependentGeneratorsOfAbelianGroup(K); ord:=List(kg,Order);
  rows:=[];
  for b in Filtered(AsList(Centre(Q)),x->Order(x)=2) do
    s:=[];
    lifts:=PreImagesRepresentative(pi,b);
    for g in GeneratorsOfGroup(C) do
      v:=IndependentGeneratorExponents(K,Comm(lifts,g));
      if not ForAll([1..Length(ord)],j->(2*v[j]) mod ord[j]=0) then Error("not involution"); fi;
      Add(s,List([1..Length(ord)],j->(2*v[j]/ord[j]) mod 2));
    od;
    Add(rows,Set(s));
  od;
  return [ord,rows];
end;;
RBruteV:=function(data,z)
  local ord,rows,y,x,options,g,good,choices,cc;
  ord:=data[1]; rows:=data[2];
  if ord=[] then return 0; fi;
  choices:=[];
  for y in z do
    options:=[];
    for x in ord do
      if x<=y then Add(options,[0,1]); else Add(options,[0]); fi;
    od;
    Add(choices,Cartesian(options));
  od;
  good:=0; cc:=0;
  for g in Cartesian(choices) do
    cc:=cc+1;
    if ForAll(rows,s->ForAny(s,r->ForAny(g,c->(c*r) mod 2=1))) then good:=good+1; fi;
  od;
  return good*CountHomV(ord,z)/cc;
end;;
ZV:=[];;
for n in [2..6] do
  for pa in Partitions(n) do
    if Maximum(pa)>1 then Add(ZV,SortedList(List(pa,x->2^x))); fi;
  od;
od;
# Automorphisms of an abelian 2-group by the usual rank-block formula.
AutAbV:=function(z)
  return CountHomV(z,z)*Product(Collected(z),p->Product([1..p[2]],j->1-1/2^j));
end;;
TestRangeV:=function(m,ids)
  local i,Q,z,w,zi,v,mu,ac,rows,left,r,acc,raw,pre,total,pairs,exps;
  acc:=[]; raw:=0; pre:=0; total:=0; pairs:=0; exps:=0;
  for i in ids do
    Q:=SmallGroup(2^m,i);
    if IsAbelian(Q) then continue; fi;
    total:=total+1;
    w:=AbelianInvariants(Q); zi:=AbelianInvariants(Centre(Q)); v:=2^m/Product(zi);
    mu:=fail; ac:=fail; rows:=fail;
    for z in ZV do
      if 2^m*Product(z)<512 or v*LowerV(w,z)>512 then continue; fi;
      if IsBound(QuickHeadV) and Length(z)=1 and Maximum(w)=2 then continue; fi;
      if IsBound(StrictV) and CountHomV(w,z)>=Product(z)*Product(zi) then continue; fi;
      # Count cyclic summands long enough at each threshold, instead of sorting.
      if ForAny(Set(zi),x->Number(zi,y->y>=x)>Number(w,y->y>=x)*Number(z,y->y>=x)) then continue; fi;
      pairs:=pairs+1;
      if mu=fail then mu:=AbelianInvariantsMultiplier(Q); fi;
      if mu=[] or Maximum(mu)<Maximum(zi) then continue; fi;
      exps:=exps+1;
      if ac=fail then ac:=Size(AutomorphismGroup(Q)); fi;
      left:=ac*AutAbV(z);
      if left>512*(CountHomV(mu,z)-1) then continue; fi;
      raw:=raw+1;
      if rows=fail then rows:=TestRowsV(Q); fi;
      if SortedList(rows[1])<>SortedList(mu) then Error("multiplier type"); fi;
      r:=RBruteV(rows,z);
      Print("direct ",[m,i,z,r],"\n");
      if left>512*r then continue; fi;
      pre:=pre+1;
      if Length(z)=1 and Maximum(w)=2 then continue; fi;
      if m<=4 and 2^m*Product(z)<>512 then continue; fi;
      Add(acc,[i,z]);
    od;
  od;
  Print("m=",m," ids ",[ids[1],Last(ids)]," counts ",[total,pairs,exps,raw,pre,Length(acc)]," survivors ",acc,"\n");
end;;
if IsBound(StrictV) then
  TestRangeV(7,[1057..1090]);
elif IsBound(QuickHeadV) then
  TestRangeV(6,[164..NrSmallGroups(64)]);
  TestRangeV(7,[1..335]);
elif IsBound(Subset128V) then
  TestRangeV(7,Subset128V);
elif IsBound(Only256V) then
  TestRangeV(8,[28047..56092]);
else
  CheckInputsV();
  for m in [3..6] do TestRangeV(m,[1..NrSmallGroups(2^m)]); od;
  TestRangeV(7,[1..1090]);
fi;
Print("DONE\n");
QUIT;
