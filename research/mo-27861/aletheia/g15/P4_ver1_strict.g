StrictV:=true;;
# Verify the P2 strict-inequality pruning for every listed pair.
for entry in [
  [16,[[3,[8,4]],[3,[16,2]],[3,[32]]]],
  [32,[[2,[8,2]],[6,[16]],[9,[8,2]],[9,[16]],[24,[16]]]],
  [64,Concatenation(List([8,12,21,38],i->[i,[4,2]]),
                   List([8,18,32,34,35,67,90,91,99,123],i->[i,[8]]))],
  [128,Concatenation([[2,[4,2]]],List([65,71,75,122,123,125,134,136,140,141,144,
                                       522,544,630,631,696,850,856,858],i->[i,[4]]))]
] do
  leftV:=[];
  for pairV in entry[2] do
    groupV:=SmallGroup(entry[1],pairV[1]);
    hV:=Product(AbelianInvariants(groupV),x->Product(pairV[2],y->Gcd(x,y)));
    if hV<Product(pairV[2])*Size(Centre(groupV)) then Add(leftV,pairV); fi;
  od;
  Print(entry[1]," remaining ",Length(leftV)," of ",Length(entry[2]),": ",leftV,"\n");
od;
Read("P4_ver1.g");
