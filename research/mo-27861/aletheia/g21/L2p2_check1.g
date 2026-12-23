# L2p2 census: class-2 2-groups P of order <= 2^K with Aut(P) a 2-group.
# For each: EZ=exp Z(P), invariants of Z, |A|, exp Z(A), exp(A/A').
# Run from g21 (cwd), K set by caller before Read, or default 7.
Read("../screenlib.g");;
ScreenSelfTest();
SizeScreen([220,100]);;
if not IsBound(L2K) then L2K:=7; fi;
if not IsBound(L2LO) then L2LO:=1; fi;
if not IsBound(L2HI) then L2HI:=infinity; fi;
L2Census:=function(n)
  local l,lo,f,k,x;
  l:=[];
  for lo in [1,401..1+400*QuoInt(NrSmallGroups(n)-1,400)] do
    f:=InputTextFile(Concatenation("../../search/out/ag_",String(n),"_",String(lo),".txt"));
    for k in [lo..Minimum(lo+399,NrSmallGroups(n))] do
      x:=SplitString(ReadLine(f)," \n");
      if Int(x[1])<>n or Int(x[2])<>k or not x[3] in ["cyc","ok","big"] then Error("census"); fi;
      if x[3]="cyc" then Add(l,0); else Add(l,Int(x[4])); fi;
    od;
    CloseStream(f);
  od;
  return l;
end;;
tot:=0;; bad:=[];; eqZ:=[];; e2:=[];;
for k in [3..L2K] do
  n:=2^k; l:=L2Census(n);
  for i in [Maximum(1,L2LO)..Minimum(L2HI,NrSmallGroups(n))] do
    s:=l[i];
    if s=0 or s<>2^LogInt(s,2) then continue; fi;
    g:=SmallGroup(n,i);
    if NilpotencyClassOfGroup(g)<>2 then continue; fi;
    z:=Centre(g); EZ:=Exponent(z);
    a:=AutSucc(g);
    if Size(a)<>s then Error("aut order mismatch"); fi;
    tot:=tot+1;
    ez:=Exponent(Centre(a));
    ea:=Exponent(a/DerivedSubgroup(a));
    if EZ=2 then Add(e2,[n,i]); fi;
    if ez>EZ then Error("lemma (3) violated"); fi;
    if ez=EZ then Add(eqZ,[[n,i],EZ,AbelianInvariants(z),s,ez,ea]); fi;
    if EZ>=4 and ez>=EZ and ea>=EZ then
      Add(bad,[n,i]); Print("NO-DROP ",[n,i]," EZ=",EZ," Z=",AbelianInvariants(z)," |A|=",s,"\n");
    fi;
  od;
  Print("order ",n," done; cumulative class2 with 2-Aut = ",tot,"\n");
od;
Print("EZ=2 count ",Length(e2),"\n");
Print("expZ(A)=EZ cases: ",Length(eqZ),"\n");
for x in eqZ do Print(x,"\n"); od;
Print("NO-DROP (EZ>=4) count ",Length(bad),"\n");
Print("DONE\n");
QUIT_GAP(0);
