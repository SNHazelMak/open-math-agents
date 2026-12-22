SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c1/test2/lib.g");;
RefSweep:=function()
  local i,P,G,Ms,N,M,tr,A,ig,id,im,in0,cache,t,eq,odd,w,a,s,b,marks,theory;
  cache:=[]; eq:=0; odd:=0; w:=0; a:=0; s:=0; b:=0; marks:=0;
  for i in [1..2328] do
    P:=SmallGroup(128,i);
    if Length(AbelianInvariants(P))<3 or not ForAny(AbelianInvariants(P),x->x mod 4=0) then continue; fi;
    Ms:=Filtered(EvKernelsToC4(P),X->not IsAbelian(X));
    if Ms=[] then continue; fi;
    A:=EvTriples(P);
    for tr in A[2] do
      N:=tr[1]; if IsAbelian(N) then continue; fi;
      G:=A[1]{tr[2]}; ig:=List(G,IdGroup); in0:=IdGroup(N);
      for M in Ms do
        if ForAny(G,X->IsSubset(X,M)) then continue; fi;
        marks:=marks+1; im:=IdGroup(M);
        if Length(Set(ig))=1 then
          s:=s+1; if im=in0 then Error("witness"); fi;
          if AbelianInvariants(M)=AbelianInvariants(N) then b:=b+1; fi;
          for id in [im[2],in0[2]] do
            if not IsBound(cache[id]) then
              t:=SmallGroup(32,id); cache[id]:=[T2(t),T4(t)];
            fi;
          od;
          if ForAny([1..2],k->cache[im[2]][k]=cache[in0[2]][k]) then Error("symmetric collision"); fi;
        elif im=in0 then
          w:=w+1;
          if Length(Set(G,AbelianInvariants))=1 then
            eq:=eq+1;
            if Length(Set(ig))=3 then a:=a+1; fi;
            t:=List(G,X->[TrT(X,Intersection(X,M)),TrT(M,Intersection(X,M))]);
            if Length(Set(t))<2 then Error("marked equal"); fi;
            if Length(Set(ig))=2 and ForAll(Combinations([1..3],2),p->(ig[p[1]]=ig[p[2]])=(t[p[1]]=t[p[2]])) then odd:=odd+1; fi;
          fi;
        fi;
      od;
    od;
    if i in [800,1600] then Print("through ",i," counts ",[marks,s,b,w,eq,a,odd],"\n"); fi;
  od;
  Print("all: [marks,symmetric,sameAb,MisoN,equalGab,threeDifferent,exactOdd] ",[marks,s,b,w,eq,a,odd],"\n");
end;;
RefSweep();;
QUIT;
