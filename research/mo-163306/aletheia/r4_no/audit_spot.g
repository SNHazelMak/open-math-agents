SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# 1. Phi = Mho_1 for every group of order 32 (exponent-2 quotient argument).
phiFail:=0;;
for i in [1..NrSmallGroups(32)] do
  g:=SmallGroup(32,i);
  mho:=SubgroupNC(g,List(g,x->x^2));
  if FrattiniSubgroup(g)<>mho then phiFail:=phiFail+1; Print("Phi fail ",i,"\n"); fi;
od;
Print("phiFail32 ",phiFail,"\n");

# 2. Formal Proposition 11: |J|=2, injective b: V->F with |F|>=4, nonzero mu.
# Equal third-term orders cannot occur unless the stated conclusions hold.
# Model V=F_2^2, J=<j>, b values in a vector space containing J.
F:=ElementaryAbelianGroup(4);;
elts:=AsList(F);;
j:=Group(First(elts,x->not IsOne(x)));;
# b assigns the three nonzero elements of some order-4 subgroup injectively.
# Here F itself is that subgroup, so b is a bijection onto F, hence meets J.
# Count: every injective b: V -> F with |F|=4 meets every order-2 subgroup.
meet:=0; total:=0;
nz:=Filtered(elts,x->not IsOne(x));
# permutations of nz as images of the three nonzero vectors; homomorphism iff product of two is the third.
for a in nz do for b in nz do if a=b then continue; fi;
  c:=a*b; if c=a or c=b or IsOne(c) then continue; fi;
  total:=total+1;
  if a in j or b in j or c in j then meet:=meet+1; fi;
od; od;
Print("injBijections ",total," meetJ ",meet,"\n");

# 3. Section C identity: a^2=1, u^2=b, [a,u]=b, b central of order 2.
# Then (a*u)^2 = 1, an involution in the u-coset.
f:=FreeGroup("a","u","b");;
rels:=[f.1^2, f.2^2/f.3, f.3^2, Comm(f.1,f.2)/f.3, Comm(f.3,f.1), Comm(f.3,f.2)];;
g:=f/rels;;
a:=g.1; u:=g.2; b:=g.3;
au2:=(a*u)^2;
Print("pc order ",Order(g)," a2=",a^2=One(g)," u2=b ",u^2=b," [a,u]=b ",Comm(a,u)=b," (au)^2=1 ",au2=One(g),"\n");
if au2<>One(g) or a*u=One(g) then Print("SQUARE FAIL\n"); QUIT_GAP(1); fi;
# centralizing case e=0: [a,u]=1 should NOT force an involution unless u^2=1.
f2:=FreeGroup("a","u","b");;
rels2:=[f2.1^2, f2.2^2/f2.3, f2.3^2, Comm(f2.1,f2.2), Comm(f2.3,f2.1), Comm(f2.3,f2.2)];;
g2:=f2/rels2;;
Print("centralizing (au)^2=1 ",(g2.1*g2.2)^2=One(g2)," u2=1 ",g2.2^2=One(g2),"\n");

# 4. One Case-2 kernel of class <=2 with elementary derived subgroup, if any at order 64:
# check J <= Z(P) and the fourth-power endomorphism on K, without assuming a witness.
checked:=0; step0:=0; fourth:=0;
for i in [1..NrSmallGroups(64)] do
  p:=SmallGroup(64,i);
  if not IsPGroup(p) then continue; fi;
  # N normal, P/N = C2^2, M normal, P/M = C4, |M|=|N|, M <> N, MN=P.
  norms:=Filtered(NormalSubgroups(p),n->Index(p,n)=4);
  for n in norms do
    if not IsElementaryAbelian(p/n) then continue; fi;
    for m in norms do
      if m=n or Index(p,m)<>4 or not IsCyclic(p/m) then continue; fi;
      if Size(m)<>Size(n) or ClosureGroup(m,n)<>p then continue; fi;
      h:=DerivedSubgroup(m); f:=DerivedSubgroup(n);
      if not IsSubgroup(Centre(m),h) or Exponent(h)>2 then continue; fi;
      if not IsSubgroup(Centre(n),f) or Exponent(f)>2 then continue; fi;
      checked:=checked+1;
      d:=Intersection(m,n); j:=Intersection(h,f); r:=ClosureGroup(h,f);
      if not IsSubgroup(Centre(p),j) then Print("J not central ",i,"\n"); QUIT_GAP(1); fi;
      step0:=step0+1;
      k:=ClosureGroup(m,FrattiniSubgroup(p));
      gens:=GeneratorsOfGroup(k);
      bad:=false;
      for x in AsList(k) do
        for y in gens do
          if (x*y)^4<>x^4*y^4 then bad:=true; break; fi;
        od;
        if bad then break; fi;
      od;
      if bad then Print("fourth fail ",i,"\n"); QUIT_GAP(1); fi;
      fourth:=fourth+1;
      if checked>=8 then break; fi;
    od;
    if checked>=8 then break; fi;
  od;
  if checked>=8 then break; fi;
od;
Print("case2class2 checked ",checked," step0 ",step0," fourth ",fourth,"\n");
Print("SPOT_OK\n");
QUIT_GAP(0);
