SizeScreen([256,100]);;
O7screen := function()
  local hom,pushouts,small,n,p,i,x,a,r,t,zs,I,Z,u,d,w,h,m,q,M,A,z,key,
        count,refined,ties,ans,ids;
  hom := function(v,y)
    return Product(v,b->Product(y,c->Gcd(b,c)));
  end;
  # Independently build the pushout for every individual multiplier map.
  pushouts := function(I,Z,m,q)
    local ep,S,M,gs,vals,D,f,g,images,N,E,b,prof,seen,k,j;
    ep := SchuMu(I,2); S := Source(ep); M := Kernel(ep);
    if not IsCentral(S,M) or not IsSubgroup(DerivedSubgroup(S),M) or
       IdGroup(S/M)<>IdGroup(I) then return "Schur cover"; fi;
    gs := IndependentGeneratorsOfAbelianGroup(M);
    if Product(gs,Order)<>Size(M) then return "multiplier generators"; fi;
    vals := Cartesian(List(gs,v->Filtered(Elements(Z),y->y^Order(v)=One(Z))));
    if Length(vals)<>m then return "multiplier map count"; fi;
    D := DirectProduct(S,Z); f := Embedding(D,1); g := Embedding(D,2);
    b := 0; seen := [];
    for images in vals do
      N := Subgroup(D,List([1..Length(gs)],j->Image(f,gs[j])*Image(g,images[j])^-1));
      E := D/N;
      if Size(E)<>Size(I)*Size(Z) then return "pushout order"; fi;
      if Size(Centre(E))<>Size(Z) then continue; fi;
      b := b+1;
      prof := [Exponent(E),Size(LowerCentralSeries(E)[3])];
      AddSet(seen,prof);
    od;
    if q<256*b then return "orbit bound too small"; fi;
    if q=256*b then
      if Length(seen)<2 then return "unbroken equality"; fi;
      return "tie";
    fi;
    return "";
  end;
  small := function(X,p)
    local A,s,Z,I,j,B,e,r,d,b,C,lo,m,q,AA;
    if IsCyclic(X) then return ""; fi;
    A := AutomorphismGroup(X); s := Size(A);
    if p<>2 then
      if s=p^PValuation(s,p) then return "odd p-group"; fi;
      return "";
    fi;
    if s<Size(X) then return "small descent"; fi;
    if s=Size(X) then
      AA := Image(IsomorphismPcGroup(A));
      if IdGroup(AA)<>IdGroup(X) and Size(AutomorphismGroup(AA))<=s and
        IdGroup(Image(IsomorphismPermGroup(AutomorphismGroup(AA))))<>IdGroup(AA) then
        return "small equality";
      fi;
    fi;
    Z := Centre(X); B := AbelianInvariants(X);
    if s=2^PValuation(s,2) and s<=65536 then
      e := Exponent(Centre(Image(IsomorphismPcGroup(A))));
      if Gcd(Exponent(Z),Maximum(B)) mod e<>0 then return "exponent descent"; fi;
    fi;
    if NilpotencyClassOfGroup(X)<3 then return ""; fi;
    I := X/Z;
    j := Index(I,Centre(I));
    r := Length(AbelianInvariants(Z)); d := Length(AbelianInvariants(I)); b := Length(B)-d;
    lo := j*hom(B,AbelianInvariants(Z))/2^b;
    if s<lo then return "determinant lower bound"; fi;
    if Maximum(B)>=Exponent(Z) and lo<j*2^(r*d-1)*Exponent(Z) then return "rank lower bound"; fi;
    m := hom(AbelianInvariantsMultiplier(I),AbelianInvariants(Z));
    q := Size(AutomorphismGroup(I))*Size(AutomorphismGroup(Z));
    if s*(m-1)<q then return "orbit lower bound"; fi;
    return "";
  end;
  for n in [4,8,16,32,64,9,27,81,243,25,125,49,343] do
    p := Factors(n)[1];
    for i in [1..NrSmallGroups(n)] do
      ans := small(SmallGroup(n,i),p);
      if ans<>"" then return [ans,n,i]; fi;
    od;
  od;
  zs := [];
  for r in [1..3] do
    for t in Cartesian(List([1..r],x->[1..7-2*r])) do
      if IsSortedList(t) then Add(zs,List(t,x->2^x)); fi;
    od;
  od;
  count := 0; refined := 0; ties := 0;
  for n in [8,16,32,64,128] do
    for i in [1..NrSmallGroups(n)] do
      I := SmallGroup(n,i);
      if IsAbelian(I) then continue; fi;
      u := Centre(I); w := AbelianInvariants(I); d := Length(w); M := fail;
      for z in zs do
        if n*Product(z)<=256 or Maximum(z) mod Exponent(u)<>0 then continue; fi;
        h := Maximum(hom(w,z),Maximum(z)*2^(Length(z)*d-1));
        if Index(I,u)*h>256 then continue; fi;
        count := count+1;
        if M=fail then
          M := AbelianInvariantsMultiplier(I); A := Size(AutomorphismGroup(I));
        fi;
        m := hom(M,z);
        Z := AbelianGroup(z); q := A*Size(AutomorphismGroup(Z));
        if q>=256*m then continue; fi;
        refined := refined+1;
        ans := pushouts(I,Z,m,q);
        if ans="tie" then ties := ties+1;
        elif ans<>"" then return [ans,n,i,z]; fi;
      od;
    od;
  od;
  if [count,refined,ties]<>[908,37,2] then return ["coverage",count,refined,ties]; fi;
  return [];
end;;
O7result := O7screen();;
if O7result=[] then Print("SCREEN PASS\n"); else Print("SCREEN FAIL ",O7result,"\n"); fi;
QUIT;
