SizeScreen([4000,24]);;
Read("derived_check.g");;

# Central product Q8 * B, identifying the quaternion involution with z in Z(B).
R2Q8Central := function(B,z)
  local A,T,eA,eB,Z,p;
  A := QuaternionGroup(IsPcGroup,8);
  T := DirectProduct(A,B); eA := Embedding(T,1); eB := Embedding(T,2);
  Z := Subgroup(T,[Image(eA,First(A,a -> Order(a)=2))*Image(eB,z)]);
  p := NaturalHomomorphismByNormalSubgroup(T,Z);
  return [Image(p),p,A,eA,eB,Z];
end;;

R2CentralScan := function(ord,ids)
  local id,B,K,B0,L,a,a0,A0,k,z,b2,h,ms,tbl,c1,c2,n0,n2,qk,qb,q0,p,m,es,J,v,dM,dB;
  tbl := [0,0,0,0,0,0];
  for id in ids do
    B := SmallGroup(ord,id);
    if Length(AbelianInvariants(B))>4 then continue; fi;
    es := Elements(B);
    c1 := Filtered(es,b -> b^2=One(B));
    c2 := Filtered(es,b -> b^4=One(B));
    for K in C4Kernels(B) do
      B0 := ClosureGroup(K,Agemo(B,2,1));
      qk := Number(c2,b -> b in K); qb := Length(c2); q0 := Number(c2,b -> b in B0);
      for h in [0,1] do
        if (h=0 and qb<>4*qk) or (h=1 and qb<>2*q0) then continue; fi;
        tbl[1] := tbl[1]+1;
        for z in Intersection(Centre(B),K) do
          if Order(z)<>2 then continue; fi;
          tbl[2] := tbl[2]+1;
          n0 := Number(c2,b -> b in K and b^2=z);
          n2 := Number(c2,b -> b in B0 and not b in K and b^2=z);
          k := Number(c1,b -> b in K);
          if (h=0 and Length(c1)<>k+3*n0) or (h=1 and Length(c1)<>k+n0+2*n2) then continue; fi;
          tbl[3] := tbl[3]+1;
          L := R2Q8Central(B,z); p := L[2];
          a0 := First(L[3],a -> Order(a)=4); A0 := Subgroup(L[3],[a0]);
          a := First(L[3],a -> not a in A0);
          b2 := First(B0,b -> not b in K);
          ms := List(GeneratorsOfGroup(K),b -> Image(L[5],b));
          if h=0 then Append(ms,List(GeneratorsOfGroup(L[3]),a -> Image(L[4],a)));
          else Append(ms,[Image(L[4],a0),Image(L[4],a)*Image(L[5],b2)]); fi;
          m := Image(p,Subgroup(Source(p),ms));
          if h=0 then J := K; else J := B0; fi;
          v := ClosureGroup(FrattiniSubgroup(J),z);
          Assert(0,FrattiniSubgroup(m)=Image(p,Image(L[5],v)));
          dM := Length(AbelianInvariants(m)); dB := Length(AbelianInvariants(B));
          Assert(0,dM>=dB and (dM<>dB or not z in FrattiniSubgroup(B)));
          Assert(0,Number(m,x -> x^2=One(m))=Length(c1) and Number(m,x -> x^4=One(m))=qb);
          if AbelianInvariants(m) <> AbelianInvariants(B) then continue; fi;
          tbl[4] := tbl[4]+1;
          if Exponent(m) <> Exponent(B) or AbelianInvariants(Centre(m)) <> AbelianInvariants(Centre(B)) then continue; fi;
          tbl[5] := tbl[5]+1;
          if IdGroup(m) <> [ord,id] then continue; fi;
          tbl[6] := tbl[6]+1;
          Print("Q8 CENTRAL HIT B=", [ord,id]," |P|=",Size(L[1])," z=",z," h nonzero=",h,
                " K=",GeneratorsOfGroup(K)," P ab=",AbelianInvariants(L[1]),"\n");
        od;
      od;
    od;
  od;
  Print("Q8 CENTRAL counts (c2 kernel/char, z tried, c1 and c2, ab, exp and center, exact) ",ord,": ",tbl,"\n");
end;;

SetAssertionLevel(1);;
R2CentralScan(16,[1..NumberSmallGroups(16)]);;
R2CentralScan(32,[1..NumberSmallGroups(32)]);;
R2CentralScan(64,[1..NumberSmallGroups(64)]);;
R2CentralScan(128,[1..NumberSmallGroups(128)]);;
QUIT;
