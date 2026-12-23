# Lp5a_rev check1b: reproduce (D) at order 128.  Source invariants for every
# nonabelian id in the list; the actual AutSucc rank only where the bound (A)
# is not already strict (u<=a), which are the only cases that can be equality.
Read("../screenlib.g");; ScreenSelfTest();;
Read("../g22/Lpg3_ids.g");; Read("Lp5a_lib.g");;
tot:=[0,0,0,0];;
ver128:=function(ids)
  local i,P,D,a,t,u,weak,c,k;
  weak:=[]; c:=[0,0,0,0];
  for i in ids do
    P:=SmallGroup(128,i);
    if IsAbelian(P) then continue; fi;
    D:=Lp5aData(P);
    a:=EaRank(P,2,infinity);
    t:=(D.d-D.s)*D.r;
    u:=D.aI+t-D.rI;
    if D.c<>D.rI or u<t or D.aI<a-D.r then ScreenFail(String(i)); fi;
    c[1]:=c[1]+1;
    if u>a then c[2]:=c[2]+1; else Add(weak,i); fi;
    if t>a then c[3]:=c[3]+1; elif u>a then c[4]:=c[4]+1; fi;
  od;
  Print("128 source [tested,newstrict,oldstrict,newonly] ",c,"\n");
  for k in [1..4] do tot[k]:=tot[k]+c[k]; od;
  Lp5aRun(128,weak);
end;;
list128:=First(LPG3_IDS,b->b[1]=128)[2];;
for chunk in [[1..700],[701..1400],[1401..Length(list128)]] do ver128(list128{chunk}); od;
Print("128 total [tested,newstrict,oldstrict,newonly] ",tot,"\n");
ScreenPass();
