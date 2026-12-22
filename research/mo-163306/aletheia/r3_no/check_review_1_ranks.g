SizeScreen([4000,24]);;
F2R3 := GF(2);;
for bR3 in [0,1] do
    matR3 := [[0,0,0,1],[0,0,1,0],[0,1,0,bR3],[1,0,bR3,0]]*One(F2R3);
    if RankMat(matR3)<>4 then Error("M rank control"); fi;
od;
for aR3 in [0,1] do
    for bR3 in [0,1] do
        matR3 := [[0,1,0,aR3],[1,0,0,bR3],[0,0,0,1],[aR3,bR3,1,0]]*One(F2R3);
        if RankMat(matR3)<>4 then Error("G_v rank control"); fi;
    od;
od;
xR3 := DirectProduct(DihedralGroup(8),DihedralGroup(8));;
fR3 := DerivedSubgroup(xR3);;
rankR3 := k -> LogInt(Size(xR3)/Number(AsList(xR3),
    x->ForAll(GeneratorsOfGroup(xR3),y->Comm(x,y) in k)),2);;
if SortedList(List(MaximalSubgroups(fR3),rankR3))<>[2,2,4] then Error("scalar rank control"); fi;
Print("Six matrix controls and one order-64 rank control passed.\n");
QUIT;
