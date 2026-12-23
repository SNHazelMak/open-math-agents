# Strict two-output pairings between spaces of dimensions n-1 and n.
SizeScreen([4000,24]);;
o6pair:=function(n)
  local a,b,full,spanx,gl,small,pencils,tests,strict,all,s,t;
  full:=Tuples(Elements(GF(2)^n),n-1);
  a:=IdentityMat(n,GF(2)){[1..n-1]};
  gl:=AsList(GL(n,2));
  small:=AsList(GL(n-1,2));
  spanx:=Filtered(Elements(GF(2)^(n-1)),x->not IsZero(x));
  pencils:=Filtered(full,b->RankMat(b)=n-1 and RankMat(a+b)=n-1 and RankMat(Concatenation(a,b))=n);
  strict:=0; tests:=0; all:=0;
  for b in pencils do
    # For n<=3 these are exactly the nonempty proper subspaces.
    if ForAny(spanx,x->RankMat([x*a,x*b])<2) then continue; fi;
    strict:=strict+1;
    for t in gl do
      if 2^LogInt(Order(t),2)<>Order(t) then continue; fi;
      tests:=tests+1;
      for s in small do
        if s*a=a*t and s*b=b*t then
          Assert(0,IsOne(s) and IsOne(t));
          all:=all+1;
        fi;
      od;
    od;
  od;
  return [strict,tests,all];
end;;
for o6n in [2,3] do Print(o6n,": strict pencils, tests, compatible pairs ",o6pair(o6n),"\n"); od;
QUIT;
