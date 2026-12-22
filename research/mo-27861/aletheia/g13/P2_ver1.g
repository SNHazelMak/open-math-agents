# Independent P2 audit: no Aut-size prefilter, no call to P2Data or P2X.
SizeScreen([200,100]);;
vstats := rec(tested:=0, cyclicZ:=0, rows:=0, x:=0, t:=0, h:=0, hh:=0, b:=0,
              big:=0, localLE:=0, abelian:=0, leInputs:=0, strictClause:=0);;
vcheck := function(G,id)
  local z, gens, D, zg, el, rows, b, row, allrows, u, csize, A, I, h, H2,
    p, r, d, phi, reg, ub, dr, n, R, X, T, inner, aa, LE, ok, zbound;
  vstats.tested := vstats.tested+1;
  z:=Centre(G); D:=DerivedSubgroup(G); gens:=GeneratorsOfGroup(G); el:=AsList(G);
  # Commutator rows on generators, with one occurrence per group element.
  rows:=[]; zg:=[];
  for b in el do
    row:=List(gens,x->Comm(b,x));
    if ForAll(row,y->y in z) then
      if not ForAll(row,y->y in D) then Error("wrong target ",id); fi;
      Add(zg,b); Add(rows,row);
    fi;
  od;
  allrows:=Set(rows); u:=Length(allrows);
  if Length(zg)<>u*Size(z) then Error("commutator kernels ",id); fi;
  if u>1 then vstats.rows:=vstats.rows+1; fi;
  if IsCyclic(z) then
    csize:=Number(el,y->ForAll(zg,b->y*b=b*y));
    if u*csize<>Size(G) then Error("pairing ",id); fi;
    vstats.cyclicZ:=vstats.cyclicZ+1;
  fi;
  h:=Product(AbelianInvariants(G/z),a->Number(AsList(z),y->y^a=One(G)));
  A:=AutomorphismGroup(G);
  H2:=Size(A)<Size(G) or (Size(A)=Size(G) and Size(Centre(A))<=Size(z));
  if Size(A)*Size(z)*u<Size(G)*h then Error("Aut prefilter ",id); fi;
  if h>u*Size(z) then vstats.big:=vstats.big+1; fi;
  if H2 and u>1 then
    vstats.h:=vstats.h+1;
    if h>=Size(z)*u then Error("strict A1 ",id); fi;
  fi;
  if not H2 and Size(A)=Size(G) and u>1 and h=Size(z)*u then
    vstats.strictClause:=vstats.strictClause+1;
    Print("equality without H2 centre clause ",id,"\n");
  fi;
  reg:=Size(G)<=40 and Size(A)<=5000;
  if reg then
    I:=InnerAutomorphismsAutomorphismGroup(A);
    X:=Filtered(AsList(A),a->ForAll(gens,x->x^-1*Image(a,x) in z)
        and ForAll(AsList(z),x->Image(a,x)=x));
    if Length(X)<>h or Number(X,a->a in I)<>u or
        not ForAll(X,a->ForAll(GeneratorsOfGroup(I),i->a*i=i*a)) then Error("X ",id); fi;
    vstats.x:=vstats.x+1;
  fi;
  if Size(G)=1 or not IsPrimePowerInt(Size(G)) then return; fi;
  p:=FactorsInt(Size(G))[1]; n:=LogInt(Size(z),p);
  R:=Filtered(AsList(z),y->y^p=One(G)); phi:=FrattiniSubgroup(G);
  dr:=LogInt(Length(R),p)*LogInt(Index(G,phi),p);
  ub:=Number(allrows,l->ForAll(l,x->x^p=One(G)));
  if ForAll(R,x->x in phi) then
    if reg then
      T:=Filtered(AsList(A),a->ForAll(gens,x->x^-1*Image(a,x) in R));
      if Length(T)<>p^dr or Number(T,a->a in I)<>ub then Error("T ",id); fi;
      vstats.t:=vstats.t+1;
    fi;
    if H2 and dr>n then
      Print("B1 active ",id," dr=",dr," n=",n," |B1:Z|=",ub,"\n");
      vstats.b:=vstats.b+1;
      if ub<p^(dr-n+1) then Error("strict B1 ",id); fi;
    fi;
  fi;
  if IsCyclic(G) then return; fi;
  if H2 and u>1 then vstats.hh:=vstats.hh+1; fi;
  ok:=Size(A)<=Size(G) and Size(A)=p^LogInt(Size(A),p);
  if IsAbelian(G) then
    vstats.abelian:=vstats.abelian+1;
    if ok<>(p=2 and Exponent(G)*2=Size(G) and Exponent(G)>2) then Error("abelian ",id); fi;
  fi;
  if not ok then return; fi;
  vstats.leInputs:=vstats.leInputs+1;
  LE:=H2 and id<>[8,3] and not (Size(A)=8 and IdGroup(A)=[8,3]);
  if LE and Size(A)=Size(G) then
    aa:=AutomorphismGroup(Image(IsomorphismPcGroup(A)));
    LE:=Size(aa)<=Size(G);
  fi;
  if LE then
    Print("LE example ",id,"\n");
    vstats.localLE:=vstats.localLE+1;
    if IsAbelian(G) or NilpotencyClassOfGroup(G)<3 or Size(z)<p^2
        or Size(G)<p*h*Size(G)/Length(zg) or Size(G)<p^3*Length(R)^2 then Error("C ",id); fi;
  fi;
end;;
Print("GAP ",GAPInfo.Version,"\n");
for vn in Concatenation([1..64],[81,125,243,343,625]) do
  for vi in [1..NrSmallGroups(vn)] do vcheck(SmallGroup(vn,vi),[vn,vi]); od;
  if vn>=64 then Print("through ",vn," ",vstats,"\n"); fi;
od;
if vstats.b=0 or vstats.strictClause=0 or vstats.t=0 or vstats.big=0 then Error("vacuous"); fi;
Print("VERIFIER PASS\n");
QUIT;
