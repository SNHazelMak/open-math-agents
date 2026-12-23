# Verifier (round 2 re-check): independent implementation of P7's filters.
# Aut(I) computed directly, multiplier via AbelianInvariantsMultiplier, good-map
# count R computed by brute force over Hom(M,Z) from an EpimorphismSchurCover.
# Env VR_M, VR_LO, VR_HI.
LoadPackage("autpgrp");;
OnBreak:=function() Print("BREAKERROR\n"); FORCE_QUIT_GAP(1); end;;
SizeScreen([400,50]);;
CosetTableDefaultMaxLimit:=2^27;;
Lg:=x->LogInt(x,2);;
HomOrd:=function(a,b) return Product(a,x->Product(b,y->Gcd(x,y))); end;;
Parts:=function(n)   # all partitions of n, descending
  local res,go;
  res:=[];
  go:=function(rem,mx,cur)
    local p;
    if rem=0 then Add(res,cur); return; fi;
    for p in Reversed([1..Minimum(rem,mx)]) do go(rem-p,p,Concatenation(cur,[p])); od;
  end;
  go(n,n,[]);
  return res;
end;;
Sub:=function(a,b)   # abelian 2-group with invariants a embeds in one with invariants b
  local k;
  for k in [1..30] do
    if Number(a,x->x>=2^k)>Number(b,x->x>=2^k) then return false; fi;
  od;
  return true;
end;;
BruteR:=function(I,z)
  local ep,S,K,kg,ko,inv,rows,x,vecs,y,cand,R,chi,ok,v,j,i,k,zs,vals;
  ep:=EpimorphismSchurCover(I); S:=Source(ep); K:=Kernel(ep);
  if Size(K)=1 then kg:=[]; else kg:=IndependentGeneratorsOfAbelianGroup(K); fi;
  ko:=List(kg,Order);
  inv:=List(Filtered(AsList(Centre(I)),x->Order(x)=2),x->PreImagesRepresentative(ep,x));
  rows:=List(inv,x->List(GeneratorsOfGroup(S),y->IndependentGeneratorExponents(K,Comm(x,y))));
  # candidate images of each generator of K in Z = prod C_z[j]
  vals:=List(ko,o->Cartesian(List(z,zz->List([0..Gcd(o,zz)-1],t->t*zz/Gcd(o,zz)))));
  if Product(vals,Length)>2^18 then return fail; fi;
  R:=0;
  for chi in Cartesian(vals) do
    ok:=true;
    for vecs in rows do
      if not ForAny(vecs,v->ForAny([1..Length(z)],j->(Sum([1..Length(ko)],i->v[i]*chi[i][j])) mod z[j]<>0)) then ok:=false; break; fi;
    od;
    if ok then R:=R+1; fi;
  od;
  return R;
end;;
M:=Int(GAPInfo.SystemEnvironment.VR_M);;
LO:=Int(GAPInfo.SystemEnvironment.VR_LO);;
HI:=Minimum(Int(GAPInfo.SystemEnvironment.VR_HI),NrSmallGroups(2^M));;
o:=10-M;;
# stats: nonabelian, pairs, Webb, tie, Phi, multexp, raw, exact, left
st:=List([1..9],x->0);;
for i in [LO..HI] do
  if i mod 1000=0 then Print("VAT ",i," ",st,"\n"); fi;
  I:=SmallGroup(2^M,i);
  if IsAbelian(I) then continue; fi;
  st[1]:=st[1]+1;
  w:=Reversed(SortedList(AbelianInvariants(I)));
  if M=9 and Length(w)>3 then Print("RANKFAIL ",i,"\n"); fi;
  c:=AbelianInvariants(Centre(I)); u:=Lg(Product(c));
  fr:=fail; mul:=fail; ai:=fail;
  for n in [Maximum(2,o)..7] do
    if M<=4 and n<>o then continue; fi;
    for pz in Parts(n) do
      if pz[1]<2 then continue; fi;
      z:=List(pz,x->2^x); ee:=z[1];
      w0:=ShallowCopy(w); w0[1]:=Maximum(w[1],ee);
      h:=Lg(HomOrd(w,z)); t0:=Lg(HomOrd(w0,z));
      if (M-u)+t0>10 then continue; fi;
      if h>=n+u then continue; fi;
      if not Sub(c,Concatenation(List(w,x->List(z,y->Gcd(x,y))))) then continue; fi;
      if Length(z)=1 and w[1]<4 then continue; fi;
      st[2]:=st[2]+1;
      if t0-h>=o then st[3]:=st[3]+1; continue; fi;
      phi:=(h=u+o);
      if Length(z)=1 and t0=u+o then
        if n=o then st[4]:=st[4]+1; continue; fi;
        phi:=true;
      fi;
      if phi then
        if fr=fail then fr:=Exponent(Intersection(Centre(I),FrattiniSubgroup(I))); fi;
        if fr<ee then st[5]:=st[5]+1; continue; fi;
      fi;
      if mul=fail then mul:=AbelianInvariantsMultiplier(I); fi;
      if Maximum(Concatenation([1],mul))<Maximum(c) then st[6]:=st[6]+1; continue; fi;
      if ai=fail then ai:=Size(AutomorphismGroup(I)); fi;
      Q:=ai*Size(AutomorphismGroup(AbelianGroup(z)));
      if Q>=1024*HomOrd(mul,z) then st[7]:=st[7]+1; continue; fi;
      R:=BruteR(I,z);
      Print("RAWSURV ",[M,i,z,Q,HomOrd(mul,z),R],"\n");
      if R=fail then Print("BRUTEFAIL ",[M,i,z],"\n"); st[9]:=st[9]+1; continue; fi;
      if Q>1024*R then st[8]:=st[8]+1; continue; fi;
      st[9]:=st[9]+1;
      Print("VKEEP ",[M,i,z,w,c,mul,ai,Q,R],"\n");
    od;
  od;
od;
Print("VDONE ",[M,LO,HI,st],"\n");
QUIT;
