SizeScreen([4000,24]);;
Read("derived_check.g");;

R2TwistedC2 := function(P0,N0,H,K,mode)
  local C,P,a,b,c,graph,N,M,B0;
  C := CyclicGroup(IsPcGroup,2);
  P := DirectProduct(P0,C); a := Embedding(P,1); b := Embedding(P,2); c := Image(b,GeneratorsOfGroup(C)[1]);
  graph := function(X,Y)
    return Subgroup(P,Concatenation(List(GeneratorsOfGroup(Y),x -> Image(a,x)),
                                   [Image(a,First(X,x -> not x in Y))*c]));
  end;
  N := graph(H,N0);
  if mode=0 then M := ClosureGroup(Image(a,K),c);
  else
    B0 := ClosureGroup(K,FrattiniSubgroup(P0));
    M := graph(B0,K);
  fi;
  return [P,N,M];
end;;

R2TwistedScan := function(ord,ids)
  local id,P0,Ms,N0,H,h,K,B0,IQ,ik,Q,V,p,c,L,P,N,M,D,ob,ft,tab,pd,el,root;
  tab := [0,0,0,0,0];;
  for id in ids do
    P0 := SmallGroup(ord,id);
    pd := DerivedSubgroup(P0);
    if Size(pd)<4 or Length(AbelianInvariants(P0))>4 then continue; fi;
    Ms := C4Kernels(P0);
    if Ms=[] then continue; fi;
    el := Filtered(Elements(P0),x -> x^2=One(P0));
    c := Length(el);
    IQ := [];
    for K in Ms do
      B0 := ClosureGroup(K,FrattiniSubgroup(P0));
      if Size(DerivedSubgroup(K))=2 then
        Add(IQ,[K,0,IdGroup(DirectProduct(K,CyclicGroup(IsPcGroup,2)))]);
      fi;
      if Size(DerivedSubgroup(B0))=2 then Add(IQ,[K,1,IdGroup(B0)]); fi;
    od;
    if IQ=[] then continue; fi;
    for N0 in KleinKernels(P0) do
      p := NaturalHomomorphismByNormalSubgroup(P0,N0); Q := Image(p);
      for h in Difference(Elements(Q),[One(Q)]) do
        H := PreImage(p,Subgroup(Q,[h]));
        if 2*Number(el,x -> x in H)<>c or Size(DerivedSubgroup(H))<>2 then continue; fi;
        tab[1] := tab[1]+1;
        ik := IdGroup(H);
        for root in Filtered(IQ,x -> x[3]=ik) do
          tab[2] := tab[2]+1;
          L := R2TwistedC2(P0,N0,H,root[1],root[2]);
          P := L[1]; N := L[2]; M := L[3];
          D := Intersection(M,N);
          if Index(P,D)<>16 then continue; fi;
          tab[3] := tab[3]+1;
          if IsSubset(Centre(P),D) then continue; fi;
          tab[4] := tab[4]+1;
          ft := NaturalHomomorphismByNormalSubgroup(P,N); V := Image(ft);
          ob := List(Difference(Elements(V),[One(V)]),v -> PreImage(ft,Subgroup(V,[v])));
          Assert(0,IdGroup(M)=IdGroup(N) and Length(Set(List(ob,H -> Number(H,x -> x^2=One(H)))))=1);
          if tab[4]<=3 then
            Print("TWIST COUNTEREXAMPLE base=", [ord,id], " P=",IdGroup(P), " kernel=",IdGroup(M),
                  " N0=",List(GeneratorsOfGroup(N0),g -> ExponentsOfPcElement(Pcgs(P0),g)),
                  " H=",List(GeneratorsOfGroup(H),g -> ExponentsOfPcElement(Pcgs(P0),g)),
                  " K=",List(GeneratorsOfGroup(root[1]),g -> ExponentsOfPcElement(Pcgs(P0),g)),
                  " twist=",root[2]," overgroups=",List(ob,IdGroup)," c1=",
                  List(ob,H -> Number(H,x -> x^2=One(H)))," derived sizes=", [Size(DerivedSubgroup(M)),Size(pd)],"\n");
          fi;
        od;
      od;
    od;
  od;
  Print("TWIST counts ",ord,": ",tab,"\n");
end;;

SetAssertionLevel(1);;
R2TwistedScan(64,[1..NumberSmallGroups(64)]);;
R2TwistedScan(128,[302,303,304,305,306,462,463,465,466,468,469,470,471,473,474,475,
 486,489,531,543,545,551,555,556,559,560,630,631,696,841,842,1018,1020,1021,1023,1044,
 1045,1047,1048,1074,1076,1077,1614,1615,1647]);;
QUIT;
