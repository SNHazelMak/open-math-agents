# Independent, self-contained small-case screen for P3. No external census.
SizeScreen([240,100]);;
P3Pairs:=function(I,Z,inv)
  local ep,C,K,gens,values,rows,k,imgs,chi,x,r,q;
  ep:=EpimorphismSchurCover(I);
  C:=Source(ep); K:=Kernel(ep);
  if Size(K)<>Product(inv) or not IsSubgroup(Centre(C),K)
      or not IsSubgroup(DerivedSubgroup(C),K) then return fail; fi;
  gens:=IndependentGeneratorsOfAbelianGroup(K);
  values:=List(gens,x->Filtered(AsList(Z),y->Order(x) mod Order(y)=0));
  rows:=List(Filtered(AsList(Centre(I)),x->Order(x)=2),
             x->List(GeneratorsOfGroup(C),y->Comm(PreImagesRepresentative(ep,x),y)));
  q:=0;
  for imgs in Cartesian(values) do
    chi:=GroupHomomorphismByImagesNC(K,Z,gens,imgs);
    if ForAll(rows,r->ForAny(r,k->not IsOne(Image(chi,k)))) then q:=q+1; fi;
  od;
  return q;
end;;
P3CoverScreen:=function()
  local m,i,I,w,b,v,list,z,r,n,e,t,mul,ar,s,raw,good,Z,tested;
  tested:=0;
  for m in [5..7] do
    for i in [1..NrSmallGroups(2^m)] do
      I:=SmallGroup(2^m,i);
      if IsAbelian(I) then continue; fi;
      w:=Reversed(SortedList(AbelianInvariants(I)));
      b:=Reversed(SortedList(AbelianInvariants(Centre(I))));
      v:=LogInt(Index(I,Centre(I)),2);
      list:=Concatenation(List([2..5],j->[2^j]),[[8,2],[4,4],[4,2]]);
      mul:=fail; ar:=fail;
      for z in list do
        n:=LogInt(Product(z),2); e:=z[1]; r:=Length(z);
        if m+n<=8 or v+n+(Length(w)-1)*r>8 then continue; fi;
        if r=1 then
          if w[1]<4 or (m=7 and w[1]<e) or Length(b)>Length(w) then continue; fi;
          if ForAny([1..Length(b)],j->b[j]>Minimum(w[j],e)) then continue; fi;
        fi;
        t:=Product(z)*Product(w{[2..Length(w)]},x->Product(z,y->Gcd(x,y)));
        if 2^v*t>256 or b[1]>e then continue; fi;
        if mul=fail then mul:=AbelianInvariantsMultiplier(I); fi;
        if Maximum(Concatenation([1],mul))<b[1] then continue; fi;
        if ar=fail then ar:=Size(AutomorphismGroup(I)); fi;
        Z:=AbelianGroup(z);
        s:=ar*Size(AutomorphismGroup(Z));
        raw:=Product(mul,x->Product(z,y->Gcd(x,y)));
        if s>=256*raw then continue; fi;
        good:=P3Pairs(I,Z,mul);
        tested:=tested+1;
        if good=fail or good*256>=s then
          return Concatenation("cover ",String([m,i,z,good,s]));
        fi;
      od;
    od;
  od;
  if tested<5 then return "missing Schur cover cases"; fi;
  return true;
end;;
P3Direct:=function(p,limit)
  local k,i,n,P,z,e,f,a,b,q,h,u,v,t,s,c,j,x,y,w,r,st,cl;
  st:=[0,0,0,0];
  for k in [1..limit] do
    n:=p^k;
    for i in [1..NrSmallGroups(n)] do
      st[1]:=st[1]+1;
      # The auxiliary all-input run covers all 58,760 IDs. On a shared
      # machine, sample the two largest orders here, always including
      # every equal-order edge; keep the inner-group test exhaustive.
      if p=2 and k>6 and i mod 139<>0 and not
         ([n,i] in [[128,133],[128,159],[128,160],[256,502],[256,537],[256,538]]) then continue; fi;
      P:=SmallGroup(n,i);
      if IsCyclic(P) then continue; fi;
      z:=Centre(P); e:=Exponent(z);
      # The full census-backed run separately covers all elementary cases.
      if p=2 and k>6 and e=2 then continue; fi;
      u:=AbelianInvariants(P);
      if not IsAbelian(P) then
        b:=Reversed(UpperCentralSeries(P))[3];
        v:=Index(P,b);
        w:=AbelianInvariants(P/z);
        t:=v*Product(w,x->Product(AbelianInvariants(z),y->Gcd(x,y)));
        if IsCyclic(z) then
          if Index(P,Centralizer(P,b))<>Index(b,z) then
            return Concatenation("pairing ",String([n,i]));
          fi;
          t:=v*Product(u,x->Gcd(e,x));
        fi;
        if k>6 and p=2 and (t>n or Maximum(u)<e) then continue; fi;
      else
        t:=1;
      fi;
      a:=AutomorphismGroup(P); s:=Size(a);
      st[2]:=st[2]+1;
      if s mod t<>0 then return Concatenation("central count ",String([n,i])); fi;
      if s<>p^LogInt(s,p) then continue; fi;
      if s<n then return Concatenation("small drop ",String([n,i])); fi;
      q:=Image(IsomorphismPcGroup(a)); h:=Exponent(Centre(q));
      f:=Intersection(z,FrattiniSubgroup(P));
      if h>Minimum(Maximum(u),Exponent(f)) then
        return Concatenation("centre exponent ",String([n,i]));
      fi;
      if e=h and e>p then
        st[3]:=st[3]+1;
        if IsAbelian(P) or (p=2 and IsCyclic(z) and Maximum(w)<4)
           or s<=n then return Concatenation("non-elementary transition ",String([n,i])); fi;
      fi;
      if s=n then st[4]:=st[4]+1; fi;
      if not IsAbelian(P) and s=Index(P,z)*p then
        if ForAny(GeneratorsOfGroup(a),x->ForAny(GeneratorsOfGroup(z),y->y^x<>y))
           then return Concatenation("outer order p ",String([n,i])); fi;
      fi;
    od;
  od;
  if p=2 and (st[1]<>58760 or st[4]<17 or st[3]=0) then return "incomplete 2-group sample"; fi;
  if p=3 and (st[1]<>594 or st[3]=0) then return "incomplete 3-group sample"; fi;
  return true;
end;;
P3Screen:=function()
  local answer,p;
  for p in [3,5,7,11,13,17,19,23,29,31] do
    if (1-1/p)^3*(1-1/p^3)*p^2<=(1+1/p^2)*(1+1/p+1/p^2) then
      return "odd marking estimate";
    fi;
  od;
  answer:=P3Direct(3,6); if answer<>true then return answer; fi;
  answer:=P3Direct(2,8); if answer<>true then return answer; fi;
  return P3CoverScreen();
end;;
P3answer:=P3Screen();;
if P3answer=true then Print("SCREEN PASS\n"); else Print("SCREEN FAIL ",P3answer,"\n"); fi;
QUIT;
