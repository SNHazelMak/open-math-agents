SizeScreen([4000,24]);;
Read("cosci/c2/test1/rootlib.g");;
TripleCheck:=function(ord,ids)
 local cache,get,st,v,tot,sub,P,M,id,tid,a,b,ev,rs,rt;
 cache:=[];st:=Runtime();v:=0;tot:=0;ev:=0;rs:=0;rt:=0;
 get:=function(i)
  local X;
  if not IsBound(cache[i]) then
   X:=SmallGroup(ord/4,i);cache[i]:=[EvInv(X),RtSig(X),RtTree(X)];
  fi;
  return cache[i];
 end;
 for sub in ids do
  if Runtime()-st>250000 then Print("CPU cap\n");break;fi;
  P:=SmallGroup(ord,sub[1]);
  for id in Set(EvKernelsToC4(P),M->IdGroup(M)[2]) do
   a:=get(id);
   for tid in sub[2] do
    b:=get(tid);tot:=tot+1;
    if a[1]=b[1] then ev:=ev+1;fi;
    if a[2]=b[2] then rs:=rs+1;fi;
    if a[3]=b[3] then rt:=rt+1;fi;
   od;
  od;
  v:=v+1;
  if v mod 200=0 then Print("Visited ",v," groups after ",Runtime()-st," ms\n");fi;
 od;
 Print("order ",ord," visited ",v," groups, kernel type pairs (including Case 1) ",tot,", EvInv/RtSig/RtTree equal ",[ev,rs,rt]," time ",Runtime()-st,"\n");
end;;
TripleCheck(ordRef,sampleRef);
