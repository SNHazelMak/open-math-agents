Read("../screenlib.g");; LoadPackage("polycyclic");; LoadPackage("cohomolo");;
P1 := function(m) local F,a,b,t,q;
  q:=2^(m-2); F:=FreeGroup("a","b","t"); a:=F.1; b:=F.2; t:=F.3;
  return Image(IsomorphismPcGroup(F/[a^(4*q),b^2,t^2,Comm(a,b),t^-1*a*t*(a^(q+1)*b)^-1,t^-1*b*t*(a^(2*q)*b)^-1]));
end;;
Exts := function(Q) local R,C;
  R:=PcGroupToPcpGroup(Q);
  C:=CRRecordByMats(R,List(Igs(R),x->IdentityMat(1,GF(2))));
  return List(ExtensionClassesCR(C),PcpGroupToPcGroup);
end;;
# positive control: pipeline must find P_m among central C2-extensions of P_m/Z0
for m in [5,6] do
  A:=P1(m); w:=Filtered(Elements(Centre(A)),x->Order(x)=2)[1];
  Q:=Image(IsomorphismPcGroup(A/Group(w)));
  L:=Exts(Q); hits:=Filtered(L,P->AutomorphismGroupPGroup(P).size=Size(P));
  Print("CONTROL m=",m," |Q|=",Size(Q)," exts=",Length(L)," hits=",Length(hits),
        " containsPm=",ForAny(hits,P->IsomorphismGroups(P,A)<>fail),"\n");
od;
# random sample of the 256-census with an independent Aut route (AutSucc = AutomorphismGroup + pc image)
Reset(GlobalMersenneTwister,17);;
src:=[150,5585,5672,13775,14465,14546,16821,26328,26429,26431];;
for i in src do
  L:=Exts(SmallGroup(256,i)); idx:=Set(List([1..6],k->Random([1..Length(L)])));
  s:=List(idx,j->Size(AutSucc(L[j])));
  Print("SAMPLE 256 ",i," n=",Length(L)," idx=",idx," auts=",s," hit=",512 in s,"\n");
od;
QUIT_GAP(0);;
