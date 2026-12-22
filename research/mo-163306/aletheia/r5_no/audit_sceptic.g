SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# (1) 2-generated 2-groups with G' not <= G^2, or G/G^2 not elementary abelian.
bad_der:=[];;
bad_exp:=[];;
for n in [8,16,32,64] do
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i);
    if not IsPGroup(G) or PrimePGroup(G)<>2 then continue; fi;
    if RankPGroup(G)>2 then continue; fi;
    S:=Agemo(G,2,1);
    D:=DerivedSubgroup(G);
    if not IsSubset(S,D) then Add(bad_der,[n,i,Size(D),Size(S)]); fi;
    Q:=G/S;
    if not IsElementaryAbelian(Q) then Add(bad_exp,[n,i,AbelianInvariants(Q)]); fi;
  od;
  Print("n=",n," bad_der=",Length(bad_der)," bad_exp=",Length(bad_exp),"\n");
od;
Print("bad_der sample ",bad_der{[1..Minimum(8,Length(bad_der))]},"\n");
Print("bad_exp sample ",bad_exp{[1..Minimum(8,Length(bad_exp))]},"\n");

# (2) Groups with cyclic squares and derived subgroup not inside the squares.
cyc_bad:=[];;
for n in [8,16,32,64,128] do
  for i in [1..NrSmallGroups(n)] do
    GG:=SmallGroup(n,i);
    if not IsPGroup(GG) or PrimePGroup(GG)<>2 then continue; fi;
    QQ:=Agemo(GG,2,1);
    if IsTrivial(QQ) or not IsCyclic(QQ) then continue; fi;
    if not IsSubset(QQ,DerivedSubgroup(GG)) then
      Add(cyc_bad,[n,i,Size(DerivedSubgroup(GG)),Size(QQ)]);
    fi;
    if RankPGroup(GG)<=2 and not IsElementaryAbelian(GG/QQ) then
      Print("2-gen cyclic-square non-elementary quotient ",[n,i],"\n");
    fi;
  od;
  Print("cyclic-square scan done ",n," bad=",Length(cyc_bad),"\n");
od;

# (3) 2-generated groups of order 128: G' not <= G^2, or G/G^2 not elementary.
bad128:=0;;
for i in [1..NrSmallGroups(128)] do
  GG:=SmallGroup(128,i);
  if RankPGroup(GG)>2 then continue; fi;
  SS:=Agemo(GG,2,1);
  if not IsSubset(SS,DerivedSubgroup(GG)) or not IsElementaryAbelian(GG/SS) then
    bad128:=bad128+1;
    if bad128<=5 then Print("128 counterex ",i," |G2|=",Size(SS)," |G'|=",Size(DerivedSubgroup(GG)),"\n"); fi;
  fi;
od;
Print("order 128 two-generated failures ",bad128,"\n");

# (4) Abelian type C_{2^k} x C2^2.
for k in [1,2,3,4] do
  AA:=AbelianGroup(Concatenation([2^k],[2,2]));
  oo:=Omega(AA,1,1);
  Print("k=",k," |A|=",Size(AA)," |A2|=",Size(Agemo(AA,2,1))," cyclic ",IsCyclic(Agemo(AA,2,1)),
        " |Omega|=",Size(oo)," rank ",RankPGroup(oo)," A/Omega cyclic ",IsCyclic(AA/oo),"\n");
od;

QUIT;
