# Verifier check: exact orbit identity behind (5).
# For each nonabelian X of order N, key = (IdGroup(X/Z(X)), AbelianInvariants(Z(X))).
# Claim of section 3: sum over iso types X with this key of q/|Aut X| equals b_*,
# where b_* = #{phi in Hom(M,Z) : Z(S/ker phi) = M/ker phi}, computed here by brute force over all maps.
SizeScreen([256,100]);;
ReadCensus := function(n)
  local res,lo,f,i,v;
  res := [];
  for lo in [1,401..1+400*QuoInt(NrSmallGroups(n)-1,400)] do
    f := InputTextFile(Concatenation("../../search/out/ag_",String(n),"_",String(lo),".txt"));
    for i in [lo..Minimum(lo+399,NrSmallGroups(n))] do
      v := SplitString(ReadLine(f)," \r\n");
      if Int(v[1])<>n or Int(v[2])<>i then Error("census row"); fi;
      res[i] := Int(v[4]);
    od;
    CloseStream(f);
  od;
  return res;
end;;
BStar := function(I,zinv,mmax)
  local ep,S,M,gs,Z,vals,ims,phi,K,b,cache,key,ok,m;
  Z := AbelianGroup(zinv);
  ep := SchuMu(I,2); S := Source(ep); M := Kernel(ep);
  if IdGroup(S/M)<>IdGroup(I) or not IsCentral(S,M) or not IsSubgroup(DerivedSubgroup(S),M) then Error("cover"); fi;
  if Size(M)=1 then
    if Size(Centre(I))=1 then return [1,1]; else return [0,1]; fi;
  fi;
  gs := IndependentGeneratorsOfAbelianGroup(M);
  vals := Cartesian(List(gs,v->Filtered(Elements(Z),y->y^Order(v)=One(Z))));
  m := Length(vals);
  if m>mmax then return fail; fi;
  b := 0; cache := [];
  for ims in vals do
    phi := GroupHomomorphismByImages(M,Z,gs,ims);
    K := Kernel(phi);
    ok := First(cache,c->c[1]=K);
    if ok=fail then
      ok := [K, Size(Centre(S/K))=Size(M)/Size(K)];
      Add(cache,ok);
    fi;
    if ok[2] then b := b+1; fi;
  od;
  return [b,m];
end;;
RunOrder := function(N,mmax)
  local s,keys,sums,i,X,Z,I,key,pos,autI,qs,k,res,bad,skipped,zinv,q,ok;
  s := ReadCensus(N);
  keys := []; sums := [];
  for i in [1..NrSmallGroups(N)] do
    X := SmallGroup(N,i);
    if IsAbelian(X) then continue; fi;
    Z := Centre(X); I := X/Z;
    key := [IdGroup(I),AbelianInvariants(Z)];
    pos := Position(keys,key);
    if pos=fail then Add(keys,key); Add(sums,0); pos := Length(keys); fi;
    sums[pos] := sums[pos] + 1/s[i];
  od;
  bad := 0; skipped := 0; ok := 0;
  for k in [1..Length(keys)] do
    I := SmallGroup(keys[k][1]); zinv := keys[k][2];
    q := Size(AutomorphismGroup(I))*Size(AutomorphismGroup(AbelianGroup(zinv)));
    res := BStar(I,zinv,mmax);
    if res=fail then skipped := skipped+1; continue; fi;
    if q*sums[k]<>res[1] then
      bad := bad+1; Print("MISMATCH ",N," ",keys[k]," q*sum=",q*sums[k]," b*=",res[1],"\n");
    else ok := ok+1; fi;
  od;
  Print(N," keys=",Length(keys)," ok=",ok," mismatch=",bad," skipped(m>",mmax,")=",skipped,"\n");
end;;
for O7N in [8,16,32,64] do RunOrder(O7N,100000); od;
RunOrder(128,2048);
Print("DONE\n");
QUIT;
