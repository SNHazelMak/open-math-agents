Read("../screenlib.g");;
ScreenSelfTest();;
SizeScreen([2000,1000]);;
L2follow:=function()
  local l,t,par,P,A,B,E,F,keep,mixed,count,lines,survive;
  lines:=Filtered(SplitString(StringFile("L2c2_check_pc.out"),"\r\n"),l->StartsWith(l,"PC [ "));
  if Length(lines)<>68 then Error("PC input"); fi;
  keep:=[]; count:=0; survive:=[];
  for l in lines do
    t:=Filtered(SplitString(l," [],"),s->Length(s)>0);
    par:=List(t{[2..6]},Int);
    if Int(t[7])<4096 then continue; fi;
    P:=PcGroupCode(Int(Last(t)),Int(t[7]));
    A:=AutSucc(P);
    E:=Exponent(Centre(P));
    if E>2 and E=Exponent(Centre(A)) and IsPGroup(A) and
       (NilpotencyClassOfGroup(P)>=3 or not IsCyclic(Centre(P))) and
       ForAll([P,A],G->E=Exponent(Intersection(Centre(G),FrattiniSubgroup(G))) and
                           Maximum(AbelianInvariants(G))>=E) then
      mixed:=2 in AbelianInvariants(Centre(P));
      Add(keep,[par,A,E,mixed]);
    fi;
  od;
  Print("BOTH LEVELS ",List(keep,r->[r[1],r[3],r[4]]),"\n");
  SortBy(keep,r->not r[4]);
  for t in keep do
    par:=t[1]; A:=t[2]; E:=t[3]; mixed:=t[4];
    Print("BEGIN ",par,"\n");
    B:=AutomorphismGroup(A);
    F:=fail;
    if IsPGroup(B) then F:=Exponent(Centre(B)); fi;
    Print("SECOND ",[par,mixed,E,Size(A),Size(B),F],"\n");
    if F=E then Add(survive,par); fi;
    count:=count+1;
  od;
  Print("SECOND DONE ",count," RETAIN ",survive,"\n");
end;;
L2follow();
QUIT_GAP(0);
