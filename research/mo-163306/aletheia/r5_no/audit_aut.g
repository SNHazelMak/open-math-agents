SizeScreen([4000,24]);;
HH:=AbelianGroup([4,2]);
AA:=AutomorphismGroup(HH);
inv:=Filtered(Elements(AA),s->Order(s)=2);
Print("involutions ",Length(inv)," |Aut|=",Size(AA),"\n");
for s in inv do
  im:=List(Elements(HH),h->(h^-1)*(h^s));
  im2:=List(im,z->(z^-1)*(z^s));
  Print("image orders ",Collected(List(im,Order))," squared-diff trivial ",ForAll(im2,z->IsOne(z)),"\n");
od;
QUIT;
