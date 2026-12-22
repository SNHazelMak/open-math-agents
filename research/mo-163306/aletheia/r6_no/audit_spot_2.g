SizeScreen([4000,24]);;
# Spot-checks for the sceptic audit. Not a witness search.
# 1. Aut derived orders used to exclude D8 and Q8.
# 2. Control 10: kernel-direction derived group sits in FE<c_y>, and the collection identity.

d8:=DihedralGroup(8); q8:=QuaternionGroup(8);
Print("aut D8 ", Order(AutomorphismGroup(d8)), " derived ",
      Order(DerivedSubgroup(AutomorphismGroup(d8))), "\n");
Print("aut Q8 ", Order(AutomorphismGroup(q8)), " sylow derived ",
      Order(DerivedSubgroup(SylowSubgroup(AutomorphismGroup(q8),2))), "\n");

L:=FreeGroup(10); a:=GeneratorsOfGroup(L);
t:=a[1]; x:=a[2]; y:=a[3]; d:=a[4]; h:=a[6]; f:=a[7]; e:=a[8]; b:=a[9]; c:=a[10];
rels:=[t^4,x^4,y^4,d^4,a[5]^2,h^4,f^4,e^2,b^2,c^4, b/h^2, x^2, y^2, c^2/h^2];
comm:=List([1..10],j->List([1..10],l->One(L)));
comm[4][1]:=f; comm[5][1]:=b;
comm[4][2]:=h; comm[4][3]:=e;
comm[6][2]:=h^2; comm[7][1]:=f^2;
comm[3][1]:=c; comm[10][3]:=h^2;
comm[10][4]:=h^2; comm[8][1]:=h^2;
comm[3][2]:=h; comm[6][3]:=h^2; comm[6][4]:=h^2;
for j in [2..10] do for l in [1..j-1] do Add(rels,Comm(a[j],a[l])/comm[j][l]); od; od;
Q:=L/rels; ep:=EpimorphismPGroup(Q,2,5); P:=Image(ep);
a:=List(GeneratorsOfGroup(Q),z->Image(ep,z));
t:=a[1]; x:=a[2]; y:=a[3]; d:=a[4]; h:=a[6]; f:=a[7]; e:=a[8]; c:=a[10];
D:=Subgroup(P,Concatenation(a{[4..10]},[x^2,y^2,t^4]));
M:=ClosureGroup(D,[x,y]); N:=ClosureGroup(D,t);
HH:=DerivedSubgroup(M); FF:=DerivedSubgroup(N); XX:=DerivedSubgroup(P);
omh:=Subgroup(P,Filtered(Elements(HH),z->z^2=One(P)));
fe:=ClosureGroup(FF,omh);
dirs:=[x,y,x*y]; overs:=List(dirs,u->ClosureGroup(N,u)); ders:=List(overs,DerivedSubgroup);
Print("control10 |P|=",Size(P)," |A|=",List(ders,Size)," [X,H]=",Size(CommutatorSubgroup(XX,HH)),"\n");
for i in [1..3] do
  cu:=Comm(dirs[i],t);
  Qy:=ClosureGroup(fe,[cu]);
  Print("dir ",i," A in FE<c> ",IsSubset(Qy,ders[i]),
        " [c,u]*c^2 ",Comm(cu,dirs[i])*cu^2=One(P),
        " c^2 in J ",cu^2 in Intersection(HH,FF),"\n");
od;
Print("done\n");
QUIT;
