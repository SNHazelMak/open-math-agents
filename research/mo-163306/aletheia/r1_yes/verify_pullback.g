SizeScreen([4000,24]);;
Read("derived_check.g");;

# Pull back C4^r -> C2^r along the characters with listed maximal kernels.
R2Lift := function(P, kernels)
  local r, C, T, eP, eC, gc, lift, gens, f, L;
  r := Length(kernels);
  C := AbelianGroup(IsPcGroup,List([1..r],i -> 4));
  T := DirectProduct(P,C);
  eP := Embedding(T,1); eC := Embedding(T,2);
  gc := IndependentGeneratorsOfAbelianGroup(C);
  lift := x -> Image(eP,x)*Image(eC,Product([1..r],
    function(i) if x in kernels[i] then return One(C); fi; return gc[i]; end));
  gens := List(GeneratorsOfGroup(P),lift);
  Append(gens,List(gc,z -> Image(eC,z^2)));
  L := Subgroup(T,gens);
  f := RestrictedMapping(Projection(T,1),L);
  return [L,f];
end;;

R2Characters := function(P)
  local f, V, K, out, W, i, j;
  f := NaturalHomomorphismByNormalSubgroup(P,FrattiniSubgroup(P));
  V := Image(f);
  K := Filtered(NormalSubgroups(V), H -> Index(V,H)=2);
  out := List(K,H -> [H,[PreImage(f,H)]]);
  for i in [1..Length(K)] do
    for j in [i+1..Length(K)] do
      W := Intersection(K[i],K[j]);
      if not ForAny(out,z -> z[1]=W) then
        Add(out,[W,List([K[i],K[j]],H -> PreImage(f,H))]);
      fi;
    od;
  od;
  return List(out,z -> [PreImage(f,z[1]),z[2]]);
end;;

R2Overgroups := function(P,N)
  local f, Q;
  f := NaturalHomomorphismByNormalSubgroup(P,N);
  Q := Image(f);
  return List(Difference(Elements(Q),[One(Q)]), q -> PreImage(f,Subgroup(Q,[q])));
end;;

R2Scan := function(ord, ids)
  local id,P,N,M,prep,pair,G,inv,ci,lift,L,f,nL,mL,gL,allM,i,tab,ig,eq,pd;
  tab := [0,0,0,0,0,0,0,0];
  for id in ids do
    P := SmallGroup(ord,id);
    pd := DerivedSubgroup(P);
    allM := C4Kernels(P);
    if allM=[] or IsTrivial(pd) then continue; fi;
    prep := fail;
    inv := Filtered(Elements(P),x -> x^2=One(P));
    for N in KleinKernels(P) do
      G := R2Overgroups(P,N);
      if DerivedSubgroup(N) = pd then continue; fi;
      i := IdGroup(DerivedSubgroup(N));
      eq := Filtered(allM,M -> IdGroup(DerivedSubgroup(M))=i and Index(P,Intersection(M,N))=16
                                 and not IsSubset(Centre(P),Intersection(M,N)));
      if eq = [] then continue; fi;
      if prep = fail then prep := R2Characters(P); fi;
      for pair in prep do
        tab[1] := tab[1]+Length(eq);
        ci := List(G,H -> Number(inv, x -> x in pair[1] and x in H));
        if Length(Set(ci)) <> 1 then continue; fi;
        tab[2] := tab[2]+Length(eq);
        lift := R2Lift(P,pair[2]); L := lift[1]; f := lift[2];
        nL := PreImage(f,N);
        for M in eq do
          mL := PreImage(f,M);
          if AbelianInvariants(mL) <> AbelianInvariants(nL) then continue; fi;
          tab[3] := tab[3]+1;
          if Exponent(mL) <> Exponent(nL) then continue; fi;
          tab[4] := tab[4]+1;
          if AbelianInvariants(Centre(mL)) <> AbelianInvariants(Centre(nL)) then continue; fi;
          tab[5] := tab[5]+1;
          if IdGroup(mL) <> IdGroup(nL) then continue; fi;
          tab[6] := tab[6]+1;
          gL := List(G,H -> PreImage(f,H));
          ig := List(gL,IdGroup);
          if Length(Set(ig))=1 then tab[7] := tab[7]+1; fi;
          if Size(DerivedSubgroup(nL))=2 then tab[8] := tab[8]+1; fi;
          if tab[6] <= 5 or Length(Set(ig))=1 then
            Print("PULLBACK ", [ord,id], " order=",Size(L)," M=",GeneratorsOfGroup(M),
                  " N=",GeneratorsOfGroup(N)," max kernels=",List(pair[2],GeneratorsOfGroup),
                  " kernel ID=",IdGroup(nL)," Gi=",ig," c1=",ci*(2^Length(pair[2])),
                  " ab=",List(gL,AbelianInvariants)," derived sizes=",
                  [Size(DerivedSubgroup(nL)),Size(DerivedSubgroup(L))],"\n");
          fi;
        od;
      od;
    od;
  od;
  Print("PULLBACK counts ",ord,": ",tab,"\n");
end;;

R2Scan(64,[1..NumberSmallGroups(64)]);;
R2Scan(128,[302,303,304,305,306,462,463,465,466,468,469,470,471,473,474,475,
 486,489,531,543,545,551,555,556,559,560,630,631,696,841,842,1018,1020,1021,1023,1044,
 1045,1047,1048,1074,1076,1077,1614,1615,1647]);;
QUIT;
