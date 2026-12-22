Gs:=OurG(B1);;
Lift:=function(E,X) local epc,Ls; epc:=Pcgs(E); Ls:=Subgroup(E,epc{[nB+1..nB+dL]}); return ClosureGroup(Ls,List(GeneratorsOfGroup(X),x->SecE(epc,x))); end;;
Print("d(G_v) in B ",List(Gs,RankPGroup)," d(B) ",RankPGroup(B),"\n");
Print("point stabiliser L0 inside image of G_v: ",List(Gs,g->IsSubset(Image(pr1,g),L0)),"\n");
Print("dim [L,B] ",RankMat(Concatenation(List(mats,m->m-One(m)))),"  dim [L,G_v] ",List(Gs,g->RankMat(Concatenation(List(Pcgs(g),x->ModMat(Image(pr1,x))-IdentityMat(dL,F))))),"\n");
Reset(GlobalMersenneTwister,7);;
dd:=[];; t0:=Runtime();; tried:=0;;
while Runtime()-t0<420000 and Length(dd)<1500 do
  tried:=tried+1;
  c:=List(Zb,z->Random(F))*Zb;
  Ex:=Extension(B,Lm,c);
  de:=RankPGroup(Ex);
  Add(dd,[de,List(Gs,X->RankPGroup(Lift(Ex,X)))]);
od;;
Print("visited ",Length(dd)," random classes of the full H^2(B,L); (d(E), d(G~_v)) distribution ",Collected(dd),"\n");
Print("Frattini classes with d(G~_2) > max(d(G~_1),d(G~_3)): ",Number(dd,x->x[1]=5 and x[2][2]>Maximum(x[2][1],x[2][3]))," of ",Number(dd,x->x[1]=5),"\n");
QUIT;
