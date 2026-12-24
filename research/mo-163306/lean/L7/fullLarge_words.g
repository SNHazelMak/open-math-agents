SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckWords:=function()
  local counts,started,n,i,P,ns,N,B,b,G,L,Gseries,Nseries,X,Y,r,s,j,k,q,
        K,h,t,calc,Z,U,elts,v,a,c,old,neww,pow,comm,add;
  counts:=[0,0,0,0,0,0,0,0]; started:=Runtime();
  pow:=function(S,d) return Subgroup(S,List(AsList(S),x->x^d)); end;
  comm:=CommutatorSubgroup; add:=ClosureGroup;
  for n in [16,32,64,128] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-started>150000 then break; fi;
      if n=64 and i mod 5<>0 then continue; fi;
      if n=128 and i mod 47<>0 then continue; fi;
      P:=SmallGroup(n,i);
      if NilpotencyClassOfGroup(P)<3 then continue; fi;
      ns:=NormalSubgroups(P);
      for N in Filtered(ns,H->Index(P,H) in [2,4] and not IsAbelian(H)) do
        Nseries:=LowerCentralSeriesOfGroup(N);
        for B in Filtered(ns,H->IsAbelian(H) and not IsSubgroup(N,H)) do
          b:=First(AsList(B),z->not z in N);
          G:=add(N,b); L:=NormalClosure(G,Subgroup(G,[b]));
          X:=[L]; Gseries:=LowerCentralSeriesOfGroup(G);
          counts[1]:=counts[1]+1;
          for r in [1..Minimum(4,Length(Nseries))] do
            if r>1 then Add(X,comm(X[r-1],N)); fi;
            Assert(0,Gseries[r]=add(Nseries[r],X[r]));
            for s in [1..r] do
              old:=comm(Nseries[r],Nseries[s]);
              neww:=comm(Gseries[r],Gseries[s]);
              K:=add(comm(X[r],Nseries[s]),comm(X[s],Nseries[r]));
              Assert(0,neww=add(old,K));
              counts[2]:=counts[2]+1;
              if neww<>old then counts[3]:=counts[3]+1; fi;
              if r=s and IsAbelian(Gseries[r]) and Size(X[r])>1 then
                counts[4]:=counts[4]+1;
              fi;
            od;
            for q in [2,4] do
              old:=pow(Nseries[r],q); neww:=pow(Gseries[r],q);
              K:=TrivialSubgroup(G);
              for h in Nseries[r] do
                for t in GeneratorsOfGroup(X[r]) do
                  calc:=Product([0..q-1],j->t^(h^j));
                  Assert(0,(h*t)^q=h^q*calc);
                  K:=add(K,calc);
                od;
              od;
              Assert(0,neww=add(old,K));
              counts[5]:=counts[5]+1;
              if neww<>old then counts[6]:=counts[6]+1; fi;
              if Size(old)>1 and old=neww then counts[7]:=counts[7]+1; fi;
              if IsSubgroup(Centralizer(G,X[r]),Nseries[r]) then
                Assert(0,neww=add(old,pow(X[r],q)));
                counts[8]:=counts[8]+1;
              fi;
            od;
          od;
        od;
      od;
    od;
  od;
  Print("Word tests ",counts," CPU ms ",Runtime()-started,"\n");
end;;
CheckWords();
QUIT;
