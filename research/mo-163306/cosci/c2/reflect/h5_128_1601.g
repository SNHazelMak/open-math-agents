SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Idx4:=function(P)
  local hom,A,res,U,W;
  hom:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
  A:=Image(hom); res:=[];
  for U in MaximalSubgroups(A) do for W in MaximalSubgroups(U) do
    if not ForAny(res,x->x=W) then Add(res,W); fi; od; od;
  return List(res,W->PreImage(hom,W));
end;;
st:=rec(groups:=0,configs:=0,faith:=0,pairsG:=0,pairsH:=0,bad:=[],badfaith:=0);;
Run:=function(n,ids,tmax)
  local id,P,L,Cs,Vs,M,N,D,Gs,Hs,gi,hi,i,j,t0,fa;
  t0:=Runtime();
  for id in ids do
    if Runtime()-t0>tmax then Print("TIMECAP ",id,"\n"); return; fi;
    P:=SmallGroup(n,id);
    if IsAbelian(P) or RankPGroup(P)<3 then continue; fi;
    st.groups:=st.groups+1;
    L:=Idx4(P);
    Cs:=Filtered(L,U->IsCyclic(P/U)); Vs:=Filtered(L,U->not IsCyclic(P/U));
    for N in Vs do
      Gs:=Filtered(MaximalSubgroups(P),X->IsSubset(X,N));
      gi:=fail;
      for M in Cs do
        D:=Intersection(M,N);
        if Index(P,D)<>16 or IdGroup(M)<>IdGroup(N) then continue; fi;
        if gi=fail then gi:=List(Gs,IdGroup); fi;
        st.configs:=st.configs+1;
        fa:=ForAll(Gs,X->not IsSubset(DerivedSubgroup(N),CommutatorSubgroup(N,X)));
        if fa then st.faith:=st.faith+1; fi;
        Hs:=List(Gs,X->Intersection(X,M)); hi:=List(Hs,IdGroup);
        for i in [1..3] do for j in [i+1..3] do
          if gi[i]=gi[j] then
            st.pairsG:=st.pairsG+1;
            if hi[i]=hi[j] then st.pairsH:=st.pairsH+1;
            else Add(st.bad,[n,id,gi,hi,fa]); if fa then st.badfaith:=st.badfaith+1; fi; fi;
          fi;
        od; od;
      od;
    od;
  od;
end;;
Run(128,[1601..2328],780000);
Print("H5 order128 range ",[1601..2328][1],"-",[1601..2328][Length([1601..2328])]," groups(d>=3) ",st.groups," configs ",st.configs," faithful ",st.faith," pairs G_i~G_j ",st.pairsG," with H_i~H_j ",st.pairsH," counterexamples ",Length(st.bad)," faithful ",st.badfaith,"\n");
Print("first bad ",st.bad{[1..Minimum(6,Length(st.bad))]},"\n");
QUIT;
