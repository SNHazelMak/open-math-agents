Read("P5_check.g");
if not IsBound(P5Range) then P5Range:=[1..21]; fi;
P5Tower:=function(s)
  local fields,a,b,pp,n,P,e,A,B,ea,eb,survivor;
  fields:=SplitString(s," \r\n");
  if Length(fields)=0 or fields[1]<>"ROW" then return; fi;
  a:=Int(fields[2]); b:=Int(fields[3]);
  if not a in P5Range or fields[8]<>"true" then return; fi;
  survivor:=fields[7]="true" and fields[9]="true";
  pp:=P5Pairs[a]; n:=pp[1]*Product(pp[3]);
  P:=PcGroupCode(Int(fields[5]),n);
  e:=pp[3][1];
  if IdGroup(P/Centre(P))<>pp{[1,2]} or Exponent(Centre(P))<>e
      or Maximum(AbelianInvariants(P))<e or Exponent(Intersection(Centre(P),FrattiniSubgroup(P)))<>e then
    Error("restore"); fi;
  A:=AutSucc(P);
  if Size(A)<>Int(fields[6]) then Error("restored Aut"); fi;
  ea:=Exponent(Centre(A));
  Print("A ",a," ",b," ",survivor," ",Size(A)," ",e," ",ea," ",SafeId(A),"\n");
  if ea=e or survivor then
    B:=AutSucc(A); eb:=Exponent(Centre(B));
    Print("B ",a," ",b," ",Size(B)," ",eb," ",SafeId(B),"\n");
    if ea=e and eb=e and IsPGroup(B) then
      Print("THIRD ",a," ",b," ",CodePcGroup(B),"\n");
    fi;
  fi;
end;;
for f in [1..3] do
  if ForAny(P5Range,i->i in [[1..8],[9..18],[19..21]][f]) then
    stream:=InputTextFile(Concatenation("P5_check_",String(f),".out"));
    while not IsEndOfStream(stream) do
      line:=ReadLine(stream); if line<>fail then P5Tower(line); fi;
    od;
    CloseStream(stream);
  fi;
od;
Print("TOWERS COMPLETE ",P5Range,"\n");
QUIT;
