SizeScreen([4000,24]);
LoadPackage("smallgrp");
# N-rigidity test: in Case-2 configs with M ~ N, how many maximal subgroups of G_v are isomorphic to N,
# and is N invariant under Aut(G_v)?  Also: for pairs G_i ~ G_j, does an isomorphism map N to N?
Idx4:=function(P)
  local hom,A,res,U,W;
  hom:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
  A:=Image(hom); res:=[];
  for U in MaximalSubgroups(A) do for W in MaximalSubgroups(U) do
    if not ForAny(res,x->x=W) then Add(res,W); fi; od; od;
  return List(res,W->PreImage(hom,W));
end;;
st:=rec(configs:=0,faith:=0,Gv:=0,uniqueN:=0,charN:=0,pairs:=0,pairsPres:=0,hist:=[],bad:=[]);
Run:=function(n,ids)
  local id,P,L,Cs,Vs,M,N,D,Gs,gi,idN,G,cnt,A,orb,i,j,iso,img,ok,faithful,B,hB;
  for id in ids do
    P:=SmallGroup(n,id);
    if IsAbelian(P) then continue; fi;
    L:=Idx4(P);
    Cs:=Filtered(L,U->IsCyclic(P/U));
    Vs:=Filtered(L,U->not IsCyclic(P/U));
    for N in Vs do
      Gs:=Filtered(MaximalSubgroups(P),X->IsSubset(X,N));
      gi:=List(Gs,IdGroup); idN:=IdGroup(N);
      if not ForAny(Cs,M->Index(P,Intersection(M,N))=16 and IdGroup(M)=idN) then continue; fi;
      st.configs:=st.configs+1;
      # faithful action of P/N on N^ab: no G_v centralises N/N'
      faithful:=ForAll(Gs,G->not IsSubset(DerivedSubgroup(N),CommutatorSubgroup(G,N)));
      if faithful then st.faith:=st.faith+1; fi;
      for G in Gs do
        st.Gv:=st.Gv+1;
        cnt:=Number(MaximalSubgroups(G),X->IdGroup(X)=idN);
        Add(st.hist,[faithful,cnt]);
        if cnt=1 then st.uniqueN:=st.uniqueN+1; fi;
        A:=AutomorphismGroup(G);
        if ForAll(GeneratorsOfGroup(A),a->Image(a,N)=N) then st.charN:=st.charN+1; fi;
      od;
      for i in [1..3] do for j in [i+1..3] do
        if gi[i]=gi[j] then
          st.pairs:=st.pairs+1;
          iso:=IsomorphismGroups(Gs[i],Gs[j]);
          A:=AutomorphismGroup(Gs[j]);
          orb:=Orbit(A,Image(iso,N),function(U,a) return Image(a,U); end);
          ok:=ForAny(orb,U->U=N);
          if ok then st.pairsPres:=st.pairsPres+1; else Add(st.bad,[n,id,faithful]); fi;
        fi;
      od; od;
    od;
  od;
end;;
Run(64,[1..267]);
Print("ORDER64 configs ",st.configs," faithful ",st.faith," Gv ",st.Gv," uniqueN ",st.uniqueN," charN ",st.charN," pairs ",st.pairs," pairsPreserveN ",st.pairsPres,"\n");
Print("hist64 ",Collected(st.hist),"\n");
Run(128,[1..2328]);
Print("ORDER128 configs ",st.configs," faithful ",st.faith," Gv ",st.Gv," uniqueN ",st.uniqueN," charN ",st.charN," pairs ",st.pairs," pairsPreserveN ",st.pairsPres,"\n");
Print("hist ",Collected(st.hist),"\n");
Print("bad ",Length(st.bad)," ",Collected(List(st.bad,x->x[3]))," first ",st.bad{[1..Minimum(8,Length(st.bad))]},"\n");
QUIT;
