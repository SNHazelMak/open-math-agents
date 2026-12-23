# Lp5a_rev check3: L2p4 quantities at maximum elementary subgroups M.
# Normal M (N=M, e=1): for each permitted kernel L (S<=L<M, [M:L]=p, L normal),
# d1 = log|{alpha : alpha fixes L pointwise, induces 1 on P/L}| (= dim Z^1(P,L) vanishing on L),
# d0 = log of the subgroup also fixing M pointwise.  Then h = d0 - dim L + r and
# rank U = r - (d1-d0) (L2p4 Section 3); gain = h - 1 - rank U >= 0 is (6).
Read("../screenlib.g");; ScreenSelfTest();; Read("Lp5a_lib.g");;
SetPrintFormattingStatus("*stdout*",false);;
L2Check:=function(n,i)
  local P,p,D,a,A,iso,Y,S,F,sub,M,choices,L,l,gx,ps,ts,ker,cx,g,next,h,u,out,r,t;
  P:=SmallGroup(n,i); p:=PrimePGroup(P); D:=Lp5aData(P); r:=D.r;
  S:=Omega(Centre(P),p,1); F:=FrattiniSubgroup(P);
  a:=EaRank(P,p,infinity);
  A:=AutomorphismGroup(P); iso:=IsomorphismPcGroup(A); Y:=Image(iso);
  Print("case ",[n,i]," class ",NilpotencyClassOfGroup(P)," [d,r,s,a,a(Aut)] ",
        [D.d,r,D.s,a,EaRank(Y,p,infinity)],"\n");
  out:=[];
  sub:=List(ConjugacyClassesSubgroups(LatticeByCyclicExtension(P,IsElementaryAbelian)),Representative);
  for M in Filtered(sub,G->Size(G)=p^a) do
    t:=LogInt(Index(ClosureGroup(F,M),F),p);
    if not IsNormal(P,M) then Print("  nonnormal maximum, t=",t,"\n"); continue; fi;
    choices:=Filtered(MaximalSubgroups(M),H->IsSubgroup(H,S) and IsNormal(P,H));
    Print("  normal maximum, t=",t,", #kernels=",Length(choices),"\n");
    for L in choices do
      l:=LogInt(Size(L),p); gx:=MinimalGeneratingSet(P);
      ps:=List(gx,x->RightCoset(L,x));
      ts:=G->List(GeneratorsOfGroup(G),y->PreImagesRepresentative(iso,y));
      ker:=Y;
      for cx in ps do
        ker:=Stabilizer(ker,Set(AsList(cx)),GeneratorsOfGroup(ker),ts(ker),OnSets);
      od;
      for g in GeneratorsOfGroup(L) do
        ker:=Stabilizer(ker,g,GeneratorsOfGroup(ker),ts(ker),OnPoints);
      od;
      next:=ker;
      for g in GeneratorsOfGroup(M) do
        next:=Stabilizer(next,g,GeneratorsOfGroup(next),ts(next),OnPoints);
      od;
      h:=LogInt(Size(next),p)-l+r; u:=r-LogInt(Index(ker,next),p);
      if h-1-u<0 or u>r then ScreenFail("L2p4 (5)/(6) violated"); fi;
      Print("    [h,rank U,r,gain=h-1-rankU] ",[h,u,r,h-1-u],"\n");
      Add(out,[h,u,r,h-1-u]);
    od;
  od;
  return out;
end;;
for c in [[64,32],[128,52],[128,117],[64,46],[729,92],[729,46]] do
  o:=L2Check(c[1],c[2]);
  if ForAny(o,x->x[4]=0 and x[1]>x[3]+1) then ScreenFail("equality with h>r+1"); fi;
  if c in [[128,117],[64,46],[729,92]] and not ForAny(o,x->x[4]=0 and x[1]=x[3]+1) then
    ScreenFail(Concatenation("expected sharp normal case with h=r+1 at ",String(c)));
  fi;
od;
ScreenPass();
