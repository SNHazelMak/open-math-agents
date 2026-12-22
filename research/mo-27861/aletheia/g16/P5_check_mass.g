Read("P5_check.g");

# Reconstruct independently of the orbit action. Directly test the centre
# of each pushout of a Schur cover by a multiplier homomorphism.
P5GoodCount:=function(I,Z)
  local ep,C,K,iso,gens,values,B,u,v,count,imgs,rels;
  ep:=EpimorphismSchurCover(I); C:=Source(ep); K:=Kernel(ep);
  if not IsPcGroup(C) then
    iso:=IsomorphismPcGroup(C); C:=Image(iso); K:=Image(iso,K);
  fi;
  gens:=IndependentGeneratorsOfAbelianGroup(K);
  values:=List(gens,k->Filtered(AsList(Z),z->Order(k) mod Order(z)=0));
  B:=DirectProduct(C,Z); u:=Embedding(B,1); v:=Embedding(B,2);
  count:=0;
  for imgs in Cartesian(values) do
    rels:=List([1..Length(gens)],i->Image(u,gens[i])*Image(v,imgs[i])^-1);
    if Size(Centre(B/Subgroup(B,rels)))=Size(Z) then count:=count+1; fi;
  od;
  return count;
end;;

P5Mass:=function(a,data)
  local pp,I,Z,q,good,groups,keys,tested,row,P,x,key,order,mass,counts;
  pp:=P5Pairs[a]; I:=SmallGroup(pp[1],pp[2]); Z:=AbelianGroup(pp[3]);
  q:=Size(AutomorphismGroup(I))*Size(AutomorphismGroup(Z));
  good:=P5GoodCount(I,Z);
  Print("CHECK ",a," pushouts with exact centre ",good,"\n");
  groups:=[]; keys:=[]; tested:=0; mass:=0; counts:=[];
  for row in data do
    P:=PcGroupCode(row[1],Size(I)*Size(Z));
    if IdGroup(P/Centre(P))<>pp{[1,2]} or AbelianInvariants(Centre(P))<>AbelianInvariants(Z) then
      Error("PC code has wrong type"); fi;
    order:=Size(AutomorphismGroup(P));
    if order<>row[2] or order<1024 then Error("order"); fi;
    key:=[order,AbelianInvariants(P),AbelianInvariants(DerivedSubgroup(P)),
          Collected(List(ConjugacyClasses(P),cl->[Size(cl),Order(Representative(cl))])),
          SortedList(List(MaximalSubgroups(P),H->[AbelianInvariants(H),AbelianInvariants(Centre(H)),Exponent(H)]))];
    for x in Positions(keys,key) do
      tested:=tested+1;
      if IsomorphismGroups(P,groups[x])<>fail then Error("isomorphic PC codes"); fi;
    od;
    Add(groups,P); Add(keys,key); Add(counts,order);
    mass:=mass+q/order;
  od;
  if mass<>good then Error("mass"); fi;
  Print("MASS ",a," types ",Length(data)," iso-tests ",tested," mass ",mass," good ",good," min ",Minimum(counts),"\n");
end;;

P5Data:=List(P5Pairs,x->[]);;
for f in [1..3] do
  stream:=InputTextFile(Concatenation("P5_check_",String(f),".out"));
  while not IsEndOfStream(stream) do
    line:=ReadLine(stream);
    if line<>fail and StartsWith(line,"ROW ") then
      fields:=SplitString(line," \r\n");
      Add(P5Data[Int(fields[2])],[Int(fields[5]),Int(fields[6])]);
    fi;
  od;
  CloseStream(stream);
od;
if not IsBound(P5Range) then P5Range:=[1..21]; fi;
for index in P5Range do P5Mass(index,P5Data[index]); od;
Print("MASS COMPLETE ",P5Range,"\n");
QUIT;
