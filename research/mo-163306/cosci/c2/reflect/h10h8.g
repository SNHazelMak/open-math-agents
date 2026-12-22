SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
st:=rec(groups:=0,pairs:=0,h10const:=0,h10ex:=[],c1elig:=0,c1fail:=0,c1ex:=[],pat:=[]);;
Scan:=function(n,ids,tmax)
 local id,P,ab,Ms,tt,tr,N,G,M,g3,gab,t0,Np,faith;
 t0:=Runtime();
 for id in ids do
  if Runtime()-t0>tmax then Print("TIMECAP at ",n," ",id,"\n"); return; fi;
  P:=SmallGroup(n,id); ab:=AbelianInvariants(P);
  if IsAbelian(P) or Length(ab)<2 or not ForAny(ab,x->x mod 4=0) or Length(ab)>5 then continue; fi;
  st.groups:=st.groups+1;
  Ms:=EvKernelsToC4(P); tt:=EvTriples(P);
  for tr in tt[2] do
   N:=tr[1]; G:=tt[1]{tr[2]};
   if NilpotencyClassOfGroup(N)<2 then continue; fi;
   Np:=DerivedSubgroup(N);
   faith:=ForAll(G,X->not IsSubset(Np,CommutatorSubgroup(N,X)));
   if not faith then continue; fi;
   for M in Ms do
    if ClosureGroup(M,N)<>P or IdGroup(M)<>IdGroup(N) then continue; fi;
    st.pairs:=st.pairs+1;
    g3:=List(G,X->Size(LowerCentralSeries(X)[Minimum(3,Length(LowerCentralSeries(X)))]));
    g3:=List(G,function(X) local L; L:=LowerCentralSeries(X); if Length(L)>=3 then return Size(L[3]); else return 1; fi; end);
    Add(st.pat,SortedList(g3));
    if Length(Set(g3))=1 then st.h10const:=st.h10const+1; if Length(st.h10ex)<5 then Add(st.h10ex,[n,id,g3,IdGroup(N),List(G,IdGroup)]); fi; fi;
    gab:=List(G,X->Size(X)/Size(DerivedSubgroup(X)));
    if Length(Set(gab))=1 then
     st.c1elig:=st.c1elig+1;
     if Index(N,CommutatorSubgroup(N,P))<>Index(M,CommutatorSubgroup(M,P)) then
      st.c1fail:=st.c1fail+1; if Length(st.c1ex)<5 then Add(st.c1ex,[n,id,IdGroup(N),Index(N,CommutatorSubgroup(N,P)),Index(M,CommutatorSubgroup(M,P)),gab]); fi;
     fi;
    fi;
   od;
  od;
 od;
 Print("DONE order ",n,"\n");
end;;
Scan(32,[1..51],60000);
Scan(64,[1..267],120000);
Print("after 64: ",st,"\n");
Scan(128,[1..2328],600000);
Print("H10/H8 visited groups ",st.groups," faithful M~N pairs ",st.pairs,"\n");
Print("H10 constant |gamma3(G_v)| triples ",st.h10const," examples ",st.h10ex,"\n");
Print("H10 patterns ",Collected(st.pat),"\n");
Print("H8 C1 eligible (equal |G_v^ab|) ",st.c1elig," failures ",st.c1fail," examples ",st.c1ex,"\n");
QUIT;
