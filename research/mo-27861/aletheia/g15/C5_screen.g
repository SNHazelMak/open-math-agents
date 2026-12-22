LoadPackage("autpgrp");;
bad := "";;
Bad := function(s) if bad = "" then bad := s; fi; end;;
PcAut := G -> Image(IsomorphismPcGroup(AutomorphismGroup(G)));;
C4Group := function(a)
  local A,x,y,q,U,T,th;
  A:=AbelianGroup(IsPcGroup,[2^a,2]); x:=A.1; y:=A.2; q:=2^(a-2); U:=AutomorphismGroup(A); T:=CyclicGroup(IsPcGroup,2);
  th:=GroupHomomorphismByImages(A,A,[x,y],[x^(q+1)*y,x^(2*q)*y]);
  if th=fail or Order(th)<>2 then return fail; fi;
  return SemidirectProduct(T,GroupHomomorphismByImages(T,U,[T.1],[th]),A);
end;;
# Explicit internal direct decomposition H = D x K with D dihedral of order 8
# and K central of type [2,q]; returns true iff found.
DirectD8 := function(H,q)
  local Z,Dr,r,s,D,K,cs;
  Z:=Centre(H); Dr:=DerivedSubgroup(H);
  if Size(Dr)<>2 or not IsSubgroup(Z,Dr) then return false; fi;
  r:=First(Elements(H),h->Order(h)=2 and not h in Z);
  if r=fail then return false; fi;
  s:=First(Elements(H),h->Order(h)=2 and r*h<>h*r);
  if s=fail then return false; fi;
  D:=Group(r,s);
  if Size(D)<>8 or IdGroup(D)<>[8,3] then return false; fi;
  cs:=ComplementClassesRepresentatives(Z,Intersection(D,Z));
  if Length(cs)=0 then return false; fi;
  K:=cs[1];
  return Size(Intersection(D,K))=1 and Size(D)*Size(K)=Size(H)
         and IsSubgroup(Z,K) and AbelianInvariants(K)=[2,q];
end;;
Scan := function(a,b)
  local A,U,T,reps,h,G,R,hits,P,H1,H2,q,j,ename,want,ninv;
  A:=AbelianGroup(IsPcGroup,[2^a,2^b]); U:=AutomorphismGroup(A); T:=CyclicGroup(IsPcGroup,2);
  reps:=Filtered(List(ConjugacyClasses(U),Representative),x->Order(x)<=2); hits:=0;
  ename:=Concatenation("family ",String(a),",",String(b));
  if b=1 then want:=10; ninv:=16; elif b=2 then want:=20; ninv:=80; elif a=5 then want:=26; ninv:=288; else want:=28; ninv:=352; fi;
  if Length(reps)<>want then Bad(Concatenation(ename," class count")); fi;
  # orbit-stabilizer: the class sizes of the representatives exhaust all g with g^2=1
  if Sum(reps,x->Size(U)/Size(Centralizer(U,x)))<>ninv then Bad(Concatenation(ename," involution count")); fi;
  if Size(A)<>2^(a+b) then Bad(Concatenation(ename," base order")); fi;
  for j in [1..Length(reps)] do
    h:=reps[j]; G:=SemidirectProduct(T,GroupHomomorphismByImages(T,U,[T.1],[h]),A); R:=AutomorphismGroupPGroup(G);
    if Size(G)<>2^(a+b+1) then Bad(Concatenation(ename," product order")); fi;
    if R.size=Size(G) then
      hits:=hits+1;
      if b<>1 then Bad(Concatenation(ename," unexpected hit")); fi;
      P:=C4Group(a);
      if IsomorphismGroups(G,P)=fail then Bad(Concatenation(ename," non-C4 hit")); fi;
      H1:=PcAut(G); q:=2^(a-2);
      if not IsPGroup(H1) or PrimePGroup(H1)<>2 or Size(H1)<>Size(G)
         or NilpotencyClassOfGroup(G)<>3 or NilpotencyClassOfGroup(H1)<>2 then Bad(Concatenation(ename," first step")); fi;
      if not DirectD8(H1,q) then Bad(Concatenation(ename," D8xCqxC2 decomposition")); fi;
      H2:=PcAut(H1);
      if Size(H2)<>1024*q or Size(H2)<>64*Size(G) then Bad(Concatenation(ename," second step")); fi;
    fi;
  od;
  if b=1 and hits<>1 then Bad(Concatenation(ename," hit count")); fi;
end;;
# Nonsplit boundary control: modular group M = <t,y | t^(2n)=y^2=1, t^y=t^(1+n)>.
Modular := function(a)
  local n,C,t,u,T,M,Ab;
  n:=2^a; C:=CyclicGroup(IsPcGroup,2*n); t:=C.1; T:=CyclicGroup(IsPcGroup,2);
  u:=GroupHomomorphismByImages(C,C,[t],[t^(1+n)]);
  M:=SemidirectProduct(T,GroupHomomorphismByImages(T,Group(u),[T.1],[u]),C);
  if Size(M)<>4*n or AutomorphismGroupPGroup(M).size<>4*n then Bad(Concatenation("modular ",String(a)," aut order")); fi;
  Ab:=Filtered(MaximalSubgroups(M),K->IsAbelian(K) and AbelianInvariants(K)=[2,n]);
  if Length(Ab)=0 or ForAny(Ab,K->ForAny(Elements(M),g->Order(g)=2 and not g in K)) then
    Bad(Concatenation("modular ",String(a)," not nonsplit"));
  fi;
end;;
# Known-answer controls.
D:=DihedralGroup(IsPcGroup,8); HD:=PcAut(D);;
if Size(HD)<>8 or IsomorphismGroups(HD,D)=fail or IdGroup(HD)<>[8,3] then Bad("D8 control"); fi;
P4:=C4Group(4); HP4:=PcAut(P4);;
if IdGroup(HP4)<>[64,196] or Size(PcAut(HP4))<>4096 then Bad("P4 control"); fi;
if not DirectD8(HP4,4) or IsomorphismGroups(HP4,DirectProduct(DihedralGroup(IsPcGroup,8),AbelianGroup(IsPcGroup,[4,2])))=fail then Bad("P4 decomposition control"); fi;
for a in [7..10] do Modular(a); od;
for a in [7..10] do Scan(a,1); od;
for a in [6..9] do Scan(a,2); od;
for a in [5..8] do Scan(a,3); od;
if bad="" then Print("SCREEN PASS\n"); else Print("SCREEN FAIL ",bad,"\n"); fi;
QUIT;
