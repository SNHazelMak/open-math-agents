# Independent of the census and of the earlier scripts.
SizeScreen([240,100]);;
S1Bases := function()
  local n,i,K,h,Q,g,aq,im,exc,ct,odd;
  exc:=[]; ct:=0; odd:=0;
  for n in [2..143] do
    if IsPrimePowerInt(n) then continue; fi;
    for i in [1..NrSmallGroups(n)] do
      K:=SmallGroup(n,i);
      if Size(Centre(K))<>1 then continue; fi;
      ct:=ct+1;
      if n<=127 and Product(AbelianInvariants(K)) mod 2=1 then
        odd:=odd+1;
        if Size(AutomorphismGroup(K))=n then return "small complete base"; fi;
      fi;
      h:=NaturalHomomorphismByNormalSubgroup(K,Last(LowerCentralSeries(K)));
      Q:=Image(h);
      if IsAbelian(Q) then continue; fi;
      g:=GeneratorsOfGroup(K); aq:=AutomorphismGroup(Q);
      im:=Subgroup(aq,List(GeneratorsOfGroup(AutomorphismGroup(K)),
        a->GroupHomomorphismByImages(Q,Q,List(g,x->Image(h,x)),List(g,x->Image(h,Image(a,x))))));
      if Size(im)<>Size(aq) then return "exceptional quotient action"; fi;
      Add(exc,[n,i,IdGroup(Q),Size(im)]);
    od;
  od;
  if [ct,odd,exc]<>[104,14,[[72,40,[8,3],8],[72,41,[8,4],24]]] then
    return "centreless catalogue";
  fi;
  return "";
end;;

# Five central relation vectors in dimension six. Enumerate up to row operations.
S1Equality := function()
  local F,V,U,B,zero,count,r,space,rows,L,images,coc,act,corr,a,b,eps;
  F:=GF(2); V:=F^5; U:=AsList(F^3); B:=IdentityMat(7,F); zero:=Zero(B[1]);
  count:=[];
  for r in [0..5] do
    count[r+1]:=0;
    for space in Subspaces(V,r) do
      count[r+1]:=count[r+1]+1;
      rows:=BasisVectors(Basis(space));
      L:=List([1..5],j->Sum([1..r],k->rows[k][j]*B[k],zero));
      if RankMat(L)<>r then return "relation rank"; fi;
      images:=ShallowCopy(B);
      if r<5 then
        images[5]:=B[6]; images[6]:=B[5]+B[6];
        act:=u->u; corr:=u->zero;
      else
        images{[1..5]}:=Inverse(L{[1..5]}{[1..5]})*L{[2,1,3,5,4]};
        act:=u->u{[2,1,3]}; corr:=u->u[1]*u[2]*B[7];
      fi;
      if images=B or RankMat(images)<>7 or images[7]<>B[7] then return "action"; fi;
      if (r<5 and images^3<>B) or (r=5 and images^2<>B) then return "action order"; fi;
      for eps in [Zero(F),One(F)] do
        coc:=function(u,v)
          return u[1]*v[1]*(L[1]+eps*B[7])+u[2]*v[2]*(L[2]+eps*B[7])
                 +u[3]*v[3]*L[3]+u[3]*v[1]*L[4]+u[3]*v[2]*L[5]+u[2]*v[1]*B[7];
        end;
        for a in U do
          for b in U do
            if coc(a,b)*images+corr(a+b)<>corr(a)+corr(b)+coc(act(a),act(b)) then
              return "forbidden lift not multiplicative";
            fi;
          od;
        od;
      od;
    od;
  od;
  if count<>[1,31,155,155,31,1] then return "row-space coverage"; fi;
  return "";
end;;

S1Local := function()
  local n,i,p,g,z,A,B,I,j,w,u,b,lo,ct,odd,tw,e,om,iso,h,act,Y,idx,autos,ids;
  ct:=0; odd:=0; tw:=0; ids:=[];
  for n in [4,8,16,32,64,9,27,81,243,25,125,49,343] do
    p:=Factors(n)[1];
    for i in [1..NrSmallGroups(n)] do
      g:=SmallGroup(n,i);
      if p<>2 then odd:=odd+1; else ct:=ct+1; fi;
      if IsCyclic(g) then continue; fi;
      A:=AutomorphismGroup(g);
      if p<>2 then
        if Size(A)=p^PValuation(Size(A),p) then return "odd prime-power image"; fi;
        continue;
      fi;
      if Size(A)<n then return "small binary decline"; fi;
      z:=Centre(g);
      if Size(A)=n then
        B:=Image(IsomorphismPcGroup(A));
        if Exponent(z)>2 and Exponent(Centre(B))>=Exponent(z) then return "equal exponent"; fi;
        if [n,i]=[8,3] and IdGroup(B)<>[8,3] then return "D8 control"; fi;
        if [n,i]=[64,31] and (IdGroup(B)<>[64,196] or Size(AutomorphismGroup(B))<>4096)
           then return "C4 m=4 control"; fi;
        Add(ids,[n,i]);
      fi;
      if IsAbelian(g) then continue; fi;
      I:=g/z; j:=Index(I,Centre(I)); w:=AbelianInvariants(I);
      u:=AbelianInvariants(g); b:=Length(u)-Length(w);
      lo:=j*Product(u,a->Product(AbelianInvariants(z),c->Gcd(a,c)))/2^b;
      if Size(A)<lo then return "shift determinant"; fi;
      if Size(A)<>2^PValuation(Size(A),2) then continue; fi;
      if Size(A)<=65536 then
        e:=Exponent(Centre(Image(IsomorphismPcGroup(A))));
        if Gcd(Maximum(u),Exponent(Intersection(z,FrattiniSubgroup(g)))) mod e<>0 then
          return "central exponent bound";
        fi;
      fi;
      if n>32 then continue; fi;
      for e in [2,4] do
        om:=Subgroup(z,Filtered(AsList(z),x->IsOne(x^e)));
        iso:=IsomorphismPermGroup(A); B:=Image(iso);
        h:=GeneratorsOfGroup(om);
        autos:=List(GeneratorsOfGroup(B),a->GroupHomomorphismByImages(om,om,h,
                        List(h,x->Image(PreImagesRepresentative(iso,a),x))));
        act:=GroupHomomorphismByImages(B,Group(autos),GeneratorsOfGroup(B),autos);
        Y:=Image(IsomorphismPcGroup(SemidirectProduct(B,act,om)));
        if Size(Y)<>Size(A)*Size(om) or RankPGroup(Y)<=Length(AbelianInvariants(B))
           or RankPGroup(Y)<3 or Exponent(Centre(Y))>Exponent(z) then
          return "twisted generator or centre bound";
        fi;
        tw:=tw+1;
      od;
    od;
  od;
  if ct<>339 or odd<>103 or tw<20 or Length(ids)<>11 or not [8,3] in ids or
     not [64,31] in ids then return "local coverage"; fi;
  for idx in [[128,133],[128,159],[128,160],[256,502],[256,537],[256,538]] do
    g:=SmallGroup(idx[1],idx[2]); B:=Image(IsomorphismPcGroup(AutomorphismGroup(g)));
    if Size(B)<>Size(g) or Exponent(Centre(B))>=Exponent(Centre(g)) or
       Size(AutomorphismGroup(B))<=Size(g) then return "large equality"; fi;
  od;
  return "";
end;;

S1Numbers := function()
  local q,n,v,d,t,r,m,e,w,ct,I,j,i,k,lim,s;
  # Weak inequalities only, before the case analysis of the small central quotients.
  ct:=0;
  for q in [1..10] do
    for r in [2..6] do
      for d in [3..10] do
        for t in [2..d] do
          for v in [2..q] do
            for n in [r+1..q] do
              if v+n+r*(d-1)-(d-t)>q then continue; fi;
              if r<>2 or n>5 then return "rank reduction"; fi;
              if t<d then
                # (lower bound on log outer order, lower bound on log twist weight)
                for s in [[4,2],[2,4]] do
                  if q+ s[2]-n<=q-s[1] then return "exposed centre"; fi;
                od;
                continue;
              fi;
              if t<>3 or n>4 or v>3 then return "short quotient list"; fi;
              for m in [q+2-n..q-1] do
                for w in Cartesian(List([1..3],x->[1..n+1])) do
                  if not IsSortedList(w) then continue; fi;
                  if v+n+Sum(w{[1,2]},a->1+Minimum(n-1,a))>q then continue; fi;
                  # For index eight, test separately the elementary and other cases.
                  if v=2 then lim:=[[1,n]]; else lim:=[[3,n],[2,n+1]]; fi;
                  for s in lim do
                    ct:=ct+1;
                    if Maximum(w)<=s[2] and Sum(w)>=m-s[1] then return "arithmetic survivor"; fi;
                  od;
                od;
              od;
            od;
          od;
        od;
      od;
    od;
  od;
  if ct=0 then return "empty arithmetic"; fi;
  for k in [8,16,32,64,128] do
    for i in [1..NrSmallGroups(k)] do
      I:=SmallGroup(k,i);
      if IsAbelian(I) then continue; fi;
      j:=Index(I,Centre(I));
      if j>8 then continue; fi;
      e:=Exponent(I/Centre(I));
      if j=4 and (e<>2 or Size(DerivedSubgroup(I))<>2) then return "index four"; fi;
      if j=8 and (e>4 or Size(DerivedSubgroup(I))>8 or
                  (e=4 and Size(DerivedSubgroup(I))>4)) then return "index eight"; fi;
      if Maximum(AbelianInvariants(I))>e*Exponent(Centre(I)) then return "quotient exponent"; fi;
    od;
  od;
  return "";
end;;

S1Run := function()
  local f,res;
  for f in [S1Bases,S1Equality,S1Numbers,S1Local] do
    res:=f(); if res<>"" then return res; fi;
  od;
  return "";
end;;
S1Result:=S1Run();;
if S1Result="" then Print("SCREEN PASS\n"); else Print("SCREEN FAIL ",S1Result,"\n"); fi;
QUIT;
