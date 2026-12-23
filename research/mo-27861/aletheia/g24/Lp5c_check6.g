Read("Lp5c_check.g");;
Read("Lp5c_sample.g");;
Read("Lp5c_ids.g");;
SampleFilter5:=function(G)
  local F,S,K,d,k,r,count,b0,deficit,T,M,A,i,j,eq,c,v,ok,x,sz;
  F:=FrattiniSubgroup(G); S:=Intersection(F,Omega(Centre(G),2,1));
  d:=RankPGroup(G); r:=LogInt(Size(S),2);
  K:=Pcgs(Omega(Centre(F),2,1)); k:=Length(K);
  T:=Filtered(Elements(F),x->IsOne(x^2)); count:=Length(T);
  if d*r>LogInt(count,2)+1 then return 1; fi;
  M:=MinimalGeneratingSet(G);
  b0:=Number(Elements(Group(K)),x->ForAll(M,y->Comm(x,y) in S));
  deficit:=d*r-LogInt(b0,2);
  if deficit>1 then return 2; fi;
  A:=List(M,g->List(K,x->ExponentsOfPcElement(K,Comm(x,g))*Z(2)));
  eq:=[];
  v:=List([1..d],i->TransposedMat(IdentityMat(d*k,GF(2)){[(i-1)*k+1..i*k]}));
  for i in [1..d] do
    Append(eq,TransposedMat(v[i]*A[i]));
    for j in [1..i-1] do Append(eq,TransposedMat(v[i]*A[j]+v[j]*A[i])); od;
  od;
  c:=d*k-RankMat(eq);
  if c>LogInt(count,2)+1 or (deficit>0 and c>k+1) then return 3; fi;
  if Size(S)<>Size(Omega(Centre(G),2,1)) then return 4; fi;
  ok:=deficit<=0 and LogInt(count,2)>=c;
  for x in Elements(G) do
    if ok then break; fi;
    if x in F or not IsOne(x^2) then continue; fi;
    sz:=Number(T,y->Comm(x,y)=One(G));
    if 1+LogInt(sz,2)>=c and (deficit<=0 or ForAll(M,y->Comm(x,y) in S)) then ok:=true; fi;
  od;
  if ok then return 0; fi;
  return 5;
end;;
Cross5:=function(row)
  local P,pc,code,i,j,k,w,rc;
  P:=SmallGroup(512,row[1]); pc:=Pcgs(P); code:=0;
  for i in [2..9] do
    for j in [1..i-1] do
      for k in [j..i-1] do
        if j=k then w:=pc[k]^2; else w:=Comm(pc[k],pc[j]); fi;
        code:=code*2+ExponentsOfPcElement(pc,w)[i];
      od;
    od;
  od;
  if code<>row[2] then Print("MISMATCH ",row," ",code,"\n"); ScreenFail("pc code"); fi;
  rc:=SampleFilter5(P);
  if rc<>row[3] or ((rc=0)<>(row[1] in ids5)) then
    Print("MISMATCH ",row," ",rc,"\n"); ScreenFail("sample filter");
  fi;
end;;
Perform(sample5,Cross5);
Print("CROSS ",Length(sample5)," by output code ",Collected(List(sample5,x->x[3])),"\n");
ScreenPass();
