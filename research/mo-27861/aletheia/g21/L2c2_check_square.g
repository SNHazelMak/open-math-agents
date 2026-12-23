Read("../screenlib.g");;
ScreenSelfTest();;
SizeScreen([2000,1000]);;
L2square:=function()
  local l,t,par,P,E,A,Q,x,y,a,z,pc,phi,large,small,g,H,B;
  large:=0; small:=0;
  for l in SplitString(StringFile("L2c2_check_pc.out"),"\r\n") do
    if not StartsWith(l,"PC [ ") then continue; fi;
    t:=Filtered(SplitString(l," [],"),s->Length(s)>0);
    par:=List(t{[2..6]},Int);
    if Int(t[7])<4096 then continue; fi;
    P:=PcGroupCode(Int(Last(t)),Int(t[7]));
    x:=First(Pcgs(P),v->Order(v)=2^(par[1]+1));
    y:=First(Pcgs(P),v->Order(v)=2 and Size(Group(x,v))=Size(P));
    if y=fail then
      y:=First(Elements(P),v->Order(v)=2 and Size(Group(x,v))=Size(P));
    fi;
    if y=fail or not x^8 in Centre(P) then Error("generators ",par); fi;
    E:=Exponent(Centre(P));
    A:=AutomorphismGroup(P);
    pc:=IsomorphismPcGroup(A);
    Q:=Image(pc);
    if E>Order(x^8) then
      large:=large+1;
      if Exponent(Intersection(Centre(Q),FrattiniSubgroup(Q)))>=E then Error("Frattini test ",par); fi;
      continue;
    fi;
    small:=small+1;
    a:=GroupHomomorphismByImages(P,P,[x,y],[x^5,y]);
    if a=fail or not a in A then Error("power map ",par); fi;
    g:=Image(pc,a);
    z:=g^2;
    if not z in Centre(Q) or Order(z)<>E then Error("central square ",par); fi;
    H:=AbelianInvariants(Centre(Q));
    if Maximum(H)<>E or Number(H,v->v=E)<>1 then Error("centre ",par); fi;
    phi:=NaturalHomomorphismByNormalSubgroup(Q,DerivedSubgroup(Q));
    B:=AbelianInvariants(Q);
    if Maximum(B)<>E or Number(B,v->v>8)<>1 or Order(Image(phi,g))<>E then Error("abelianization ",par); fi;
    Print("SQUARE ",[par,E,H,B],"\n");
  od;
  if [large,small]<>[22,20] then Error("counts ",[large,small]); fi;
  Print("SQUARE PASS ",[large,small],"\n");
end;;
L2square();
QUIT_GAP(0);
