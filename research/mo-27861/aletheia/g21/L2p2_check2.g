# L2p2 check 2: 2-groups Q of order 2^k (k<=L2K) with nilpotency class 3 and
# Aut(Q) a 2-group: report every Q whose Aut(Q) has class <= 2.
Read("../screenlib.g");;
ScreenSelfTest();
SizeScreen([220,100]);;
if not IsBound(L2K) then L2K:=7; fi;
if not IsBound(L2LO) then L2LO:=1; fi;
if not IsBound(L2HI) then L2HI:=infinity; fi;
if not IsBound(L2KMIN) then L2KMIN:=3; fi;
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
tot:=0;; hist:=[0,0,0,0,0,0,0,0,0,0,0,0];; low:=[];;
for k in [L2KMIN..L2K] do
  n:=2^k; l:=L2Census(n);
  for i in [Maximum(1,L2LO)..Minimum(L2HI,NrSmallGroups(n))] do
    s:=l[i];
    if s=0 or s<>2^LogInt(s,2) then continue; fi;
    g:=SmallGroup(n,i);
    if NilpotencyClassOfGroup(g)<>3 then continue; fi;
    a:=AutSucc(g);
    if Size(a)<>s then Error("aut order mismatch"); fi;
    tot:=tot+1;
    c:=NilpotencyClassOfGroup(a);
    hist[c]:=hist[c]+1;
    if c<=2 then Add(low,[n,i]); Print("LOW ",[n,i]," classAut=",c,"\n"); fi;
  od;
  Print("order ",n," done; class-3 with 2-Aut so far ",tot," hist ",hist,"\n");
od;
Print("class(Aut)<=2 count ",Length(low),"\n");
Print("DONE\n");
QUIT_GAP(0);
