SizeScreen([4000,24]);; LoadPackage("smallgrp");;
start9:=Runtime();; cap9:=140000;;
Read("tails.g");;
Read("diagnose.g");;
Read("../r8_yes/build.g");;
ActualTails9:=function(p)
  local M,N,D,e,x,y,z,act,r,profile,m,n;
  M:=p[2]; N:=p[3]; D:=p[4]; e:=AsList(D);
  x:=First(GeneratorsOfGroup(M),w->not w in D);
  y:=First(GeneratorsOfGroup(M),w->not w in ClosureGroup(D,x));
  z:=First(GeneratorsOfGroup(N),w->not w^2 in D);
  act:=u->PermList(List(e,w->Position(e,w^u)));
  r:=Tails9(D)(act(z),act(x),act(y));
  profile:=function(G)
    local l;
    l:=List(ConjugacyClasses(G),Size);
    return List([1..Length(r[1])],j->Sum(Filtered(l,k->k>=2^j)));
  end;
  m:=profile(M); n:=profile(N);
  if r[2]<>n or ForAny([1..Length(m)],j->m[j]<r[1][j] or m[j]>r[3][j]) then Error("class bounds"); fi;
  return r;
end;;

TestTails9:=function()
  local n,i,P,ms,ns,M,N,D,ct,p,file,r,row,ids;
  ct:=[0,0,0]; ids:=[];
  for n in [32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-start9>cap9 then Print("LIMIT ",ct,"\n"); return; fi;
      P:=SmallGroup(n,i); ct[1]:=ct[1]+1;
      if RankPGroup(P)<3 then continue; fi;
      ms:=EvKernelsToC4(P); if ms=[] then continue; fi;
      ns:=List(EvTriples(P)[2],v->v[1]);
      for M in ms do for N in ns do
        D:=Intersection(M,N); if 16*Size(D)<>n then continue; fi;
        r:=ActualTails9([P,M,N,D]); ct[2]:=ct[2]+1;
        if Separate9(r)<>fail then ct[3]:=ct[3]+1; fi;
      od; od;
    od;
    Print("SMALL ",n," ",ct,"\n");
  od;
  for file in ["../r8_yes/cand_128_1621.g","../r8_yes/cand_256_53064.g","cand_Q128.g","cand_Q256.g","cand_R53066.g"] do
    if Runtime()-start9>cap9 then Print("LIMIT ",ct,"\n"); return; fi;
    Read(file);
    if file[1]='.' then p:=CallFuncList(ValueGlobal("Marking8"),[]); else p:=CallFuncList(ValueGlobal("Marking9"),[]); fi;
    AddSet(ids,IdGroup(p[4])); N:=p[3];
    if Index(N,DerivedSubgroup(N))<32 or NilpotencyClassOfGroup(N)<=2 or ForAny(MaximalSubgroupClassReps(N),IsAbelian) then
      Error("current N filters");
    fi;
    Print("MARK ",file," ",Index(N,DerivedSubgroup(N))," ",NilpotencyClassOfGroup(N)," no abelian maximal ",ActualTails9(p),"\n");
    Check9(p);
  od;
  i:=0;
  for row in Filtered(Rows9("outerA.g"),w->w[1]=13595) do
    if Runtime()-start9>cap9 then Print("LIMIT ",ct,"\n"); return; fi;
    p:=Build8(256,row[1],row[3]); AddSet(ids,IdGroup(p[4])); r:=ActualTails9(p);
    Print("13595 ",r,"\n"); i:=i+1;
  od;
  Print("ALLDONE ",ct," ",ids," ",i," ",Runtime()-start9,"\n");
end;;
TestTails9();
QUIT;
