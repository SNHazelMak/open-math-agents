# Verifier V1: orbit-local hypothesis (2) of P1 tested directly.
# Find nonabelian P with elementary centre, Aut(P) a p-group, and
#   |Aut P| < |P|,  or  |Aut P| = |P| and |Z(Aut P)| <= |Z(P)|.
# P1 implies the only such P with |P| <= p^10 is D8 (fixed).
SizeScreen([200,100]);;
V1Census:=function(n)
  local l,lo,f,k,x;
  l:=[];
  for lo in [1,401..1+400*QuoInt(NrSmallGroups(n)-1,400)] do
    f:=InputTextFile(Concatenation("../../search/out/ag_",String(n),"_",String(lo),".txt"));
    for k in [lo..Minimum(lo+399,NrSmallGroups(n))] do
      x:=SplitString(ReadLine(f)," \n");
      if Int(x[1])<>n or Int(x[2])<>k then Error("census"); fi;
      if x[3]="cyc" then Add(l,0); else Add(l,Int(x[4])); fi;
    od;
    CloseStream(f);
  od;
  return l;
end;;
V1Ext:=function(n,usecensus)
  local p,l,i,g,s,a,z,hits,cand;
  p:=SmallestRootInt(n); hits:=[]; cand:=0;
  if usecensus then l:=V1Census(n); fi;
  for i in [1..NrSmallGroups(n)] do
    if usecensus then
      s:=l[i];
      if s=0 or s>n then continue; fi;
    fi;
    g:=SmallGroup(n,i);
    if IsAbelian(g) then continue; fi;
    z:=Centre(g);
    if Exponent(z)<>p then continue; fi;
    a:=AutomorphismGroup(g);
    s:=Size(a);
    if s<>p^LogInt(s,p) or s>n then continue; fi;
    cand:=cand+1;
    if s<n then Add(hits,[i,"smaller"]);
    elif Size(Centre(a))<=Size(z) then Add(hits,[i,"equal",Size(z),Size(Centre(a))]); fi;
  od;
  Print("n=",n," candidates(|A|<=|P|, pAut, elemZ, nonab)=",cand," hits=",hits,"\n");
end;;
for V1n in [8,16,32,64,128,256] do V1Ext(V1n,true); od;
for V1n in [27,81,243,729,125,625,3125,343,2401,16807] do V1Ext(V1n,false); od;
Print("DONE\n");
QUIT;
