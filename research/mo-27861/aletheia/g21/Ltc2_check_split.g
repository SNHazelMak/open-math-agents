# Independent second-edge control via central C2 factors of Aut(P).
src:=StringFile("Ltc2_check_iter.g");;
Read(InputTextString(src{[1..PositionSublist(src,"LtcWalk:=")-1]}));
SplitCheck:=function(P)
  local B,W,d,Y,A,s,split;
  B:=AutSucc(P); W:=Omega(Centre(B),2,1);
  split:=not IsSubgroup(FrattiniSubgroup(B),W);
  Y:=DirectProduct(CyclicGroup(IsPcGroup,2),B);
  A:=Size(AutomorphismGroup(Y));
  d:=Length(AbelianInvariants(B));
  if split then
    if A mod 3<>0 then Error("missing order three"); fi;
  else
    if A<>Size(W)*2^d*Size(AutomorphismGroup(B)) then Error("block order"); fi;
  fi;
  s:=A*2*Size(W);
  return [Size(P),Size(B),d,AbelianInvariants(Centre(B)),split,Size(Y),s];
end;;
for pair in [[8,3],[16,8],[16,6],[32,11],[32,17],[64,31],[64,51],[128,133],
             [128,160],[256,502],[256,538],[512,2014],[512,2041]] do
  test:=SplitCheck(SmallGroup(pair[1],pair[2]));
  if test[5]=(pair=[8,3]) then Error("unexpected complement"); fi;
  Print("SPLIT ",pair," ",test,"\n");
od;
P:=DihedralGroup(IsPcGroup,16);;
Y:=LtcStep(P,AutomorphismGroup(P),[2]);;
T:=LtcStep(Y,AutomorphismGroup(Y),[2]);;
test:=SplitCheck(P);;
if test[6]<>64 or Size(Y)<>64 or test[7]<>Size(T) or not LtcPower(Size(T)) then Error("D16"); fi;
Print("D16 ",IdGroup(P)," ",test,"\n");
Print("SPLIT COMPLETE\n");
QUIT;
