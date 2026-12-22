SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
invR3 := x->Filtered(AsList(x),y->IsOne(y^2));;
omR3 := x->Group(invR3(x));;
drR3 := x->DerivedSubgroup(omR3(x));;
checkR3 := function(p,m,n,t,profiles)
    local d,z,gs,k,j,ab;
    d := Intersection(m,n); z := t^2; j := drR3(d);
    gs := Filtered(MaximalSubgroups(p),g->IsSubgroup(g,n));
    k := First(MaximalSubgroups(p),g->IsSubgroup(g,m));
    ab := g->AbelianInvariants(Image(NaturalHomomorphismByNormalSubgroup(p,g)));
    if Index(p,d)<>16 or ab(m)<>[4] or ab(n)<>[2,2]
       or z in d or not z in Centre(p) or Order(z)<>2 or not z in n
       or k<>ClosureGroup(m,Group(z))
       or omR3(p)<>ClosureGroup(omR3(m),Group(z))
       or omR3(n)<>ClosureGroup(omR3(d),Group(z))
       or Size(j)<>2 or drR3(m)<>j or drR3(n)<>j
       or ForAny(gs,g->drR3(g)<>j)
       or (IdGroup(m)=IdGroup(n))=profiles
       or (Length(Set(List(gs,g->Length(invR3(g)))))=1)<>profiles then
        Error("central even involution control failed");
    fi;
    Print("P, M, N: ",[IdGroup(p),IdGroup(m),IdGroup(n)],"; I(D)=",Length(invR3(d)),
          "; I(G_v)=",List(gs,g->Length(invR3(g))),"; |T(D)'|=",Size(j),"\n");
end;;

fR3 := [CyclicGroup(4),CyclicGroup(2),CyclicGroup(4),DihedralGroup(8)];;
pR3 := CallFuncList(DirectProduct,fR3);;
aR3 := List([1..4],i->Image(Embedding(pR3,i),fR3[i]));;
tR3 := GeneratorsOfGroup(aR3[3])[1];;
mR3 := Group(Concatenation(List([1,2],i->GeneratorsOfGroup(aR3[i])[1]),GeneratorsOfGroup(aR3[4])));;
nR3 := Group(Concatenation([GeneratorsOfGroup(aR3[1])[1]^2,tR3],GeneratorsOfGroup(aR3[4])));;
checkR3(pR3,mR3,nR3,tR3,false);

aR3 := DihedralGroup(8);; bR3 := QuaternionGroup(8);;
hR3 := DirectProduct(aR3,bR3);;
aaR3 := Image(Embedding(hR3,1),aR3);; bbR3 := Image(Embedding(hR3,2),bR3);;
mapR3 := NaturalHomomorphismByNormalSubgroup(hR3,Group(
    GeneratorsOfGroup(Centre(aaR3))[1]*GeneratorsOfGroup(Centre(bbR3))[1]));;
xR3 := Image(mapR3);; yR3 := CyclicGroup(4);;
pR3 := DirectProduct(xR3,yR3);;
mR3 := Image(Embedding(pR3,1),xR3);;
dR3 := Image(Embedding(pR3,1),Image(mapR3,aaR3));;
tR3 := Image(Embedding(pR3,2),GeneratorsOfGroup(yR3)[1]);;
nR3 := ClosureGroup(dR3,Group(tR3));;
checkR3(pR3,mR3,nR3,tR3,true);
QUIT;
