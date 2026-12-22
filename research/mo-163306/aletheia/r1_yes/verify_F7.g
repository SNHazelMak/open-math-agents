SizeScreen([4000,24]);;
Read("cand_F7.g");;
Read("../../evolve/evaluate.g");;
F7Scan := function()
  local totals, base, config, k, b, P, N, m, fun, ref, j, best, start, seed, tested, st;
  fun:=[AbelianInvariants,Exponent,G->Size(Centre(G)),
        G->Size(DerivedSubgroup(G)),G->Number(G,x->x^2=One(G)),
        G->Size(FrattiniSubgroup(G))];
  totals:=List([1..Length(fun)+2],j->0); best:=0; tested:=0;
  start:=Runtime();
  for config in [[2,2,"a"],[2,3,"t"],[2,2,"plain"],[3,2,"a"],[2,3,"plain"],[3,3,"plain"]] do
    base:=CallFuncList(F7Base,config);
    for k in [[0,0],[1,0],[2,0],[0,1],[1,1],[2,1],[0,2]] do
      for seed in [11..18] do
        if Runtime()-start>120000 then
          Print("F7 partial: tests=",tested," reason counts=",totals,"\n"); return;
        fi;
        b:=F7Quotient(base,seed,k[1],k[2]);
        if b=fail then continue; fi;
        P:=b[1]; N:=b[2];
        if Size(P)<512 or Size(P)>8192 or IsAbelian(P) then continue; fi;
        tested:=tested+1; ref:=[];
        st:=List([1..Length(fun)+2],j->0);
        for m in EvKernelsToC4(P) do
          if Index(P,Intersection(m,N))<>16 then continue; fi;
          for j in [1..Length(fun)] do
            if not IsBound(ref[j]) then ref[j]:=fun[j](N); fi;
            if fun[j](m)<>ref[j] then break; fi;
          od;
          if j=Length(fun) and fun[j](m)=ref[j] then
            if EvIso(m,N) then j:=Length(fun)+2; else j:=Length(fun)+1; fi;
            Print("F7 near match ",[config,seed,k,Size(P),j]," ",EvEvaluate(P),"\n");
          fi;
          st[j]:=st[j]+1;
          if best<j and j<=Length(fun) then
            best:=j;
            Print("F7 closest so far ",[config,seed,k,Size(P),j]," mismatch=",
                  [fun[j](m),ref[j]],"\n");
          fi;
        od;
        totals:=totals+st;
      od;
    od;
  od;
  Print("F7 complete: tests=",tested," reason counts=",totals,"\n");
end;;
F7Scan();
EvMain();
QUIT;
