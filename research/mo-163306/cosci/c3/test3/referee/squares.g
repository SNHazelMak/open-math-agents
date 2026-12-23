SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("aletheia/r9_yes/cand_R53066.g");;
orig:=Marking9();;
pi:=NaturalHomomorphismByNormalSubgroup(orig[1],LowerCentralSeries(orig[1])[3]);;
B:=Image(pi);; mb:=Image(pi,orig[2]);; nb:=Image(pi,orig[3]);;
W:=DerivedSubgroup(B);;
pg:=Pcgs(B);;
a:=pg[5];; bb:=pg[6];; x:=pg[4];; y:=pg[2]*pg[3];; t:=pg[1];;
c:=Comm(a,bb);; d:=Comm(a,t);; w:=a^2;; u:=Comm(bb,x);; v:=Comm(bb,y);; r:=t^2;;
Mp:=Subgroup(B,[c,u,v]);;
Print("M'=claimed ",DerivedSubgroup(mb)=Mp," expM ",Exponent(mb)," expN ",Exponent(nb)," expB ",Exponent(B),"\n");
Print("Z elem ",IsElementaryAbelian(Centre(mb))," ",IsElementaryAbelian(Centre(nb))," |Z| ",Size(Centre(mb))," ",Size(Centre(nb)),"\n");
Print("ab ",AbelianInvariants(B)," M4 ",Size(Agemo(mb,2,2))," w in M'M4 ",w in ClosureGroup(Mp,Agemo(mb,2,2)),"\n");
# Squares of a-coordinate 1 vectors, modulo M'. W is central of exponent 2, so
# squares depend only on the image in <a,b,x,y>.
bad:=[];
for mask in [0..7] do
  g:=a*bb^(mask mod 2)*x^(QuoInt(mask,2) mod 2)*y^(QuoInt(mask,4) mod 2);
  if not g^2/w in Mp then Add(bad,[mask,g^2]); fi;
od;
Print("a-coordinate-1 squares outside w M' : ",Length(bad),"\n");
Print("sample square of a: ",a^2=w," of a*bb: ",(a*bb)^2/w in Mp," of a*x*y: ",(a*x*y)^2/w in Mp,"\n");
# Part A verbal subgroup on the preimage of Z(N) is the whole of Z(N), since class 2.
ZN:=Centre(nb);
Print("Z(N) squares in N': ",ForAll(ZN,z->z^2 in DerivedSubgroup(nb)),"\n");
QUIT;
