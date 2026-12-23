# Cross-check the direct map counts by feeding independent Schur-extension
# coordinates to the author's Smith form and subspace-lattice sum.
Read("O8_core.g");;
LoadPackage("polycyclic");;
O8Control:=function(n,i,z,want)
  local g,pc,q,ep,t,iso,k,gens,orders,basis,lifts,rows,b,y,r;
  g:=SmallGroup(n,i);
  pc:=IsomorphismPcpGroup(g);
  q:=Image(pc);
  ep:=SchurExtensionEpimorphism(q);
  t:=TorsionSubgroup(Kernel(ep));
  iso:=IsomorphismPcGroup(t);
  k:=Image(iso);
  gens:=IndependentGeneratorsOfAbelianGroup(k);
  orders:=List(gens,Order);
  basis:=Pcgs(Omega(Centre(g),3,1));
  lifts:=List(GeneratorsOfGroup(g),x->PreImagesRepresentative(ep,Image(pc,x)));
  rows:=[];
  for b in basis do
    y:=PreImagesRepresentative(ep,Image(pc,b));
    Add(rows,List(lifts,x->IndependentGeneratorExponents(k,Image(iso,Comm(y,x)))));
  od;
  r:=GoodCountP(3,[orders,rows,Length(basis)],z);
  Print([n,i,z]," M=",orders," R=",r,"\n");
  if r<>want then Error("different R"); fi;
end;;
O8Control(243,2,[9,3],576);
O8Control(243,26,[27],24);
O8Control(243,28,[27],6);
O8Control(729,87,[9],12);
O8Control(729,300,[9],432);
O8Control(729,370,[9],18);
O8Control(2187,4378,[9],0);
Print("O8 Mobius controls complete\n");
QUIT_GAP(0);
