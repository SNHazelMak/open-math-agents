SizeScreen([4000,24]);;
# Verifier abelian-section screen for draft_2 Lemmas 32v and 32y (Z = D/F of index 4 in Y with Y/Z ~ C4).
VTestAb:=function(inv)
  local Y,res,Z,q,t,twoY,twoZ,phi,E,Y2,EY2,typ,int,c;
  Y:=AbelianGroup(IsPcGroup,inv); res:=[];
  twoY:=Group(List(GeneratorsOfGroup(Y),x->x^2),One(Y));
  phi:=NaturalHomomorphismByNormalSubgroup(Y,FrattiniSubgroup(Y));
  Y2:=Omega(Y,2,1);
  for Z in NormalSubgroups(Y) do
    if Index(Y,Z)<>4 or not IsCyclic(Y/Z) then continue; fi;
    t:=First(AsList(Y),x->Order(Image(NaturalHomomorphismByNormalSubgroup(Y,Z),x))=4);
    twoZ:=Group(List(GeneratorsOfGroup(Z),x->x^2),One(Y));
    int:=Intersection(Z,twoY);
    c:=[AbelianInvariants(Z),Size(int),int=ClosureGroup(twoZ,t^4),
        Size(Image(phi,Z)), Image(phi,Z)=Image(phi,Y2), Order(t)];
    AddSet(res,c);
  od;
  Print(inv," : [Ztype, |Z cap 2Y|, Z cap 2Y = <t^4,2Z>, |E|, E = pi(Y[2]), ord t]\n");
  for c in res do Print("   ",c,"\n"); od;
end;;
for inv in [[16,2,2,2],[8,4,2,2],[4,4,4,2],[4,4,2,2,2],[8,2,2,2,2]] do VTestAb(inv); od;
Print("DONE vabelian\n");
QUIT;
