SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# A word of binary covectors, paired with left-normed associative brackets.
# Each coefficient vector is indexed by a tuple of basis vectors.
PairBrB:=function(w)
  local n,a,b,r,s;
  n:=Length(w);
  if n=1 then return w[1]; fi;
  a:=PairBrB(w{[1..n-1]});
  b:=PairBrB(w{[2..n]});
  r:=KroneckerProduct([a],[w[n]])[1];
  s:=KroneckerProduct([b],[w[1]])[1];
  return r+s;
end;;
CheckBrB:=function(d,n)
  local V,B,words,w,s1,s2,a,b,c;
  V:=GF(2)^d;
  B:=BasisVectors(Basis(V)); words:=Filtered(AsList(V),v->not IsZero(v));
  c:=[0,0,0];
  for w in Tuples(words,n-1) do
    s1:=List(B,x->PairBrB(Concatenation(w,[x])));
    s2:=List(B,x->PairBrB(Concatenation([x],w)));
    a:=d-RankMat(s1); b:=d-RankMat(s2);
    Assert(0,a<=1 and b<=1);
    c:=c+[1,a,b];
  od;
  Print("d=",d," n=",n," [prefixes,tail nullities,head nullities] ",c,"\n");
end;;
for nB in [3..7] do CheckBrB(2,nB); od;
for nB in [3..4] do CheckBrB(3,nB); od;
CheckMaxB:=function(P,s)
  local g,A,k,h;
  k:=LowerCentralSeriesOfGroup(P);
  if Length(k)<4 or Index(P,k[2])<>4 then return; fi;
  for A in MaximalSubgroups(P) do
    for g in AsList(A) do
      if g in k[2] then continue; fi;
      s[1]:=s[1]+1;
      if not (g^2 in k[3]) then
        Assert(0,Size(A)=Order(g));
        s[2]:=s[2]+1;
      fi;
    od;
  od;
end;;
ssB:=[0,0];;
for jB in [16,32,64,128] do
 for iB in [1..NumberSmallGroups(jB)] do CheckMaxB(SmallGroup(jB,iB),ssB); od;
od;
Print("maximal subgroup check ",ssB,"\n");
QUIT;
