# L2p2 check 3: local lemmas of L2p2 on all class-2 2-groups of order <= 2^L2K
# with Aut a 2-group (census filter, Aut recomputed).
# (a) every inner automorphism is sigma_psi with psi in Hom(W,CZ), W=P/ZP'  (trivial on CZ)
# (b) for E=exp CZ>=4: every central automorphism alpha has displacement f:P->CZ, a hom
#     killing P', Omega_1(CZ) and Omega_w(CZ) (2^w=exp W); f is A-equivariant;
#     and if exp W >= E then f(CZ)=1 and f(P)^2 <= P^E P'.
# (c) |CZ|<=4 classification of class-2 groups with 2-group Aut.
Read("../screenlib.g");;
ScreenSelfTest();
SizeScreen([220,100]);;
if not IsBound(L2K) then L2K:=7; fi;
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
Om:=function(C0,j) return Subgroup(C0,Filtered(AsList(C0),t->t^(2^j)=One(C0))); end;;
nE4:=0;; ncent:=0;; nwbig:=0;; small:=[];;
for k in [3..L2K] do
  n:=2^k; l:=L2Census(n);
  for i in [1..NrSmallGroups(n)] do
    s:=l[i];
    if s=0 or s<>2^LogInt(s,2) then continue; fi;
    g:=SmallGroup(n,i);
    if NilpotencyClassOfGroup(g)<>2 then continue; fi;
    CZ:=Centre(g); EZ:=Exponent(CZ); D:=DerivedSubgroup(g);
    ZD:=ClosureGroup(CZ,D); w:=LogInt(Exponent(g/ZD),2);
    # (a) inner automorphisms: displacement g->[g,x] lies in CZ, kills CZ and P'
    for x in GeneratorsOfGroup(g) do
      if not ForAll(GeneratorsOfGroup(g),y->Comm(y,x) in CZ) then Error("(a) values"); fi;
      if not ForAll(GeneratorsOfGroup(ZD),y->Comm(y,x)=One(g)) then Error("(a) kills ZP'"); fi;
    od;
    if Size(CZ)<=4 then Add(small,[[n,i],AbelianInvariants(CZ),IsSubgroup(FrattiniSubgroup(g),CZ)]); fi;
    if EZ<4 then continue; fi;
    nE4:=nE4+1;
    A:=AutomorphismGroup(g);
    if Size(A)<>s then Error("aut order"); fi;
    iso:=IsomorphismPcGroup(A);
    C:=PreImage(iso,Centre(Image(iso)));
    O1:=Om(CZ,1); Ow:=Om(CZ,Minimum(w,LogInt(EZ,2)));
    PE:=ClosureGroup(D,List(AsList(g),y->y^EZ));
    for a in AsList(C) do
      ncent:=ncent+1;
      fx:=function(y) return y^-1*Image(a,y); end;
      if not ForAll(AsList(g),y->fx(y) in CZ) then Error("(b) central values"); fi;
      if not ForAll(GeneratorsOfGroup(g),y->ForAll(GeneratorsOfGroup(g),
           yy->fx(y*yy)=fx(y)*fx(yy))) then Error("(b) hom"); fi;
      if not ForAll(GeneratorsOfGroup(D),y->fx(y)=One(g)) then Error("(b) P'"); fi;
      if not ForAll(AsList(O1),y->fx(y)=One(g)) then Error("(b) Omega1"); fi;
      if not ForAll(AsList(Ow),y->fx(y)=One(g)) then Error("(b) Omega_w"); fi;
      if not ForAll(GeneratorsOfGroup(A),b->ForAll(GeneratorsOfGroup(g),
           y->fx(Image(b,y))=Image(b,fx(y)))) then Error("(b) equivariance"); fi;
      if 2^w>=EZ then
        if Order(a)>1 then nwbig:=nwbig+1; fi;
        if not ForAll(AsList(CZ),y->fx(y)=One(g)) then Error("(b) f(CZ)=1"); fi;
        if not ForAll(GeneratorsOfGroup(g),y->fx(y)^2 in PE) then Error("(b) squares"); fi;
      fi;
    od;
  od;
  Print("order ",n," done: E>=4 groups ",nE4,", central automorphisms tested ",ncent,
        ", nontrivial ones with exp W>=E ",nwbig,"\n");
od;
Print("class 2, |CZ|<=4 (id, CZ invariants, CZ<=Frattini):\n");
for x in small do Print(x,"\n"); od;
Print("L2p2 CHECK3 PASS\nDONE\n");
QUIT_GAP(0);
