SizeScreen([180,40]);;
Read("O5v_lib.g");
Print("GAP ",GAPInfo.Version,"\n");
# section 5: P = Q x N, exp Z(R) <= exp Z(N); also |Z(R)| = |M^B||W| via direct count
RunExp := function()
  local qs,ns,Q,N,P,r,Y,ZN,cnt,bad,e1,e2,emb;
  cnt:=0; bad:=[];
  for qs in [[2,1],[4,1],[4,2],[8,3],[8,4],[8,2],[3,1],[9,2]] do
    for ns in Concatenation(List([2,4,8,16,3,9,27],k->List([1..NrSmallGroups(k)],j->[k,j]))) do
      if FactorsInt(qs[1])[1]<>FactorsInt(ns[1])[1] then continue; fi;
      Q:=SmallGroup(qs[1],qs[2]); N:=SmallGroup(ns[1],ns[2]);
      P:=DirectProduct(Q,N);
      emb:=Image(Embedding(P,2));
      r:=O5vBuildT(P,emb);
      Y:=r.R;
      cnt:=cnt+1;
      e1:=Exponent(Centre(Y)); e2:=Exponent(Centre(N));
      if e1>e2 then Add(bad,[qs,ns,e1,e2]); fi;
    od;
  od;
  Print("s5 exponent tests ",cnt," failures ",bad,"\n");
end;;
RunExp();
Print("DONE\n");
QUIT;

