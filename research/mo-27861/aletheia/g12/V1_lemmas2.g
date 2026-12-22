# Verifier V1: test the orbit-independent lemmas of P1 on all small groups with
# elementary centre (no p-group Aut hypothesis needed for these).
# Usage: set V1ORDERS before reading.
SizeScreen([200,100]);;
V1Check:=function(g)
  local ucs,p,n,z,f,r,d,b,u,t,c,j,l,A,K,KD,ZF,N,hD,x,ok,res,I,sub,v,h,m,bnd,y,cent,Y,lo,hi;
  n:=Size(g); p:=SmallestRootInt(n);
  if IsAbelian(g) then return "ab"; fi;
  z:=Centre(g);
  if Exponent(z)<>p then return "nonelem"; fi;
  r:=LogInt(Size(z),p);
  f:=FrattiniSubgroup(g);
  d:=LogInt(Index(g,f),p);
  c:=NilpotencyClassOfGroup(g);
  A:=AutomorphismGroup(g);
  if not IsSubgroup(f,z) then
    # Sec 1: |Out| >= p^(r+1), i.e. |A| >= p*|P|
    if Size(A) mod p^(r+1) <> 0 and Size(A)*Size(z) < p^(r+1)*n then return "FAIL split"; fi;
    if Size(A)*Size(z) < p^(r+1)*n then return "FAIL split order"; fi;
    return "split";
  fi;
  ucs:=Reversed(UpperCentralSeries(g)); b:=ucs[3]; if ucs[2]<>z then Error("ucs"); fi;
  u:=LogInt(Index(b,z),p); t:=r*d-u;
  # Sec 2 general facts
  if not IsAbelian(CommutatorSubgroup(b,f)) or Size(CommutatorSubgroup(b,f))<>1 then return "FAIL [B,F]"; fi;
  if not IsSubgroup(z,Agemo(b,p)) then return "FAIL B^p"; fi;
  Y:=ClosureGroup(b,f); l:=LogInt(Index(Y,f),p);
  if l=1 and t<r then return "FAIL l=1"; fi;
  if l>=2 and t<l*(r-1) then return "FAIL l>=2"; fi;
  if t<r and r>=2 and l>0 then return "FAIL BleF"; fi;
  if u>=r*(d-1)+1 and Centralizer(g,b)<>f then return "FAIL CPB"; fi;
  if l>0 then return ["notBleF",t-r]; fi;
  j:=ucs[Minimum(4,Length(ucs))];
  if not ForAll(GeneratorsOfGroup(j),x->x^p in b) or not IsSubgroup(b,DerivedSubgroup(j)) then return "FAIL J/B"; fi;
  v:=LogInt(Size(Intersection(j,f))/Size(b),p);
  res:=[];
  for KD in [b,z] do
    N:=ClosureGroup(KD,ClosureGroup(Agemo(f,p),CommutatorSubgroup(f,g)));
    hD:=LogInt(Index(f,N),p);
    K:=A;
    for x in GeneratorsOfGroup(N) do K:=Stabilizer(K,x,OnPoints); od;
    for x in GeneratorsOfGroup(f) do K:=Stabilizer(K,Set(List(z,y->y*x)),OnSets); od;
    for x in GeneratorsOfGroup(g) do K:=Stabilizer(K,Set(List(b,y->x*y)),OnSets); od;
    bnd:=d*u+r*hD-r*Binomial(d,2);
    if Size(K)<p^bnd then return ["FAIL (5)",IdGroup(g),Size(K),bnd]; fi;
    Add(res,[LogInt(Size(K),p),bnd]);
    if IsIdenticalObj(KD,b) then
      h:=hD;
      sub:=Filtered(AsList(g),y->ConjugatorAutomorphism(g,y) in K);
      if not ForAll(sub,y->y in j) then return "FAIL innerJ"; fi;
      if t<r and not ForAll(sub,y->y in f) then return "FAIL inner"; fi;
      m:=(d-1)*u-r*Binomial(d,2)+r*h-v;
      if t<r and Size(K)*Size(z)<Length(sub)*p^m then return "FAIL (6)"; fi;
      if c<=4 and t<r and h<>v then return "FAIL h=v"; fi;
    fi;
  od;
  return ["ok",c,d,r,u,t,h,v,res];
end;;
V1Run:=function(n)
  local i,s,cnt,key,g;
  cnt:=rec();
  for i in [1..NrSmallGroups(n)] do
    g:=SmallGroup(n,i);
    s:=V1Check(g);
    if IsString(s) and Length(s)>=4 and s{[1..4]}="FAIL" then Print("!!! ",n," ",i," ",s,"\n"); fi;
    if IsList(s) and not IsString(s) and IsString(s[1]) and Length(s[1])>=4 and s[1]{[1..4]}="FAIL" then Print("!!! ",n," ",i," ",s,"\n"); fi;
    if IsString(s) then key:=s; else key:=s[1]; fi;
    if not IsBound(cnt.(key)) then cnt.(key):=0; fi;
    cnt.(key):=cnt.(key)+1;
    if not IsString(s) and s[1]="ok" and s[6]<s[4] then Print("tight ",n," ",i," ",s,"\n"); fi;
  od;
  Print("n=",n," ",cnt,"\n");
end;;
for V1n in V1ORDERS do V1Run(V1n); od;
Print("DONE\n");
QUIT;

