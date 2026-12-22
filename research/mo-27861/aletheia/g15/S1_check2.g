SizeScreen([240,100]);;
S1Census := function()
  local n,first,f,line,i,a,g,B,Y,ct,eq,tags,id,k,e,c;
  ct:=0; eq:=0; tags:=[0,0,0];
  for n in [4,8,16,32,64,128,256] do
    c:=0;
    for first in [1,401..1+400*QuoInt(NrSmallGroups(n)-1,400)] do
      f:=InputTextFile(Concatenation("../../search/out/ag_",String(n),"_",String(first),".txt"));
      if f=fail then Error("missing chunk"); fi;
      for i in [first..Minimum(first+399,NrSmallGroups(n))] do
        line:=SplitString(ReadLine(f)," \t\r\n");
        if [Int(line[1]),Int(line[2])]<>[n,i] then Error("row mismatch"); fi;
        ct:=ct+1;
        if line[3]="cyc" then
          if not IsCyclic(SmallGroup(n,i)) then Error("false skip"); fi;
          c:=c+1; continue;
        fi;
        if not line[3] in ["ok","big"] then Error("status"); fi;
        a:=Int(line[4]);
        if a<n then Error("shrinkage"); fi;
        if a>n then continue; fi;
        eq:=eq+1; g:=SmallGroup(n,i);
        B:=AutomorphismGroup(g); Y:=Image(IsomorphismPcGroup(B));
        id:=IdGroup(Y); k:=Size(AutomorphismGroup(Y));
        e:=[Exponent(Centre(g)),Exponent(Centre(Y))];
        if Size(B)<>a or id<>[Int(line[5]),Int(line[6])] or
           (e[1]>2 and e[1]=e[2]) then Error("equality edge"); fi;
        if k>n then tags[1]:=tags[1]+1;
        elif id=[n,i] then tags[2]:=tags[2]+1;
        elif id=[8,3] and [n,i]=[8,2] then tags[3]:=tags[3]+1;
        else Error("unresolved"); fi;
        Print([n,i]," -> ",id," |Aut^2|=",k," centre exponents=",e,"\n");
      od;
      CloseStream(f);
    od;
    if c<>1 then Error("cyclic count"); fi;
  od;
  if [ct,eq,tags]<>[58759,17,[15,1,1]] then Error("coverage"); fi;
  Print("rows=",ct," equalities=",eq," growth, fixed, to D8=",tags,"\n");
end;;
S1Census();;
Print("DONE\n");
QUIT;
