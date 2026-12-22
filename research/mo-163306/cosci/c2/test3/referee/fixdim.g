SizeScreen([4000,24]);;
Skip1:=true;;
Read("cosci/c2/gen1/hybrid.g");;
B:=P1;; pc:=Pcgs(B);; F:=GF(2);;
idx:=Filtered([1..Length(cls1)],i->res1[i]<>fail and res1[i][1]=8 and res1[i][2]=false);;
L0:=Representative(cls1[idx[1]]);;
S:=RightCosets(Q1,L0);; n:=Length(S);;
V:=IdentityMat(n,F);;
U:=List([2..n],i->V[1]+V[i]);;
PermMat:=g->List(S,s->V[Position(S,s*g)]);;
ModMat:=g->List(U,u->SolutionMat(U,u*PermMat(g)));;
Lm:=GModuleByMats(List(pc,g->ModMat(Image(pr1,g))),F);;
dL:=Lm.dimension;;
Gs:=OurG(B1);;
I:=IdentityMat(dL,F);;
LeftFix:=function(g)
 local blocks,horiz;
 blocks:=List(Pcgs(g),x->ModMat(Image(pr1,x))-I);
 horiz:=TransposedMat(Concatenation(List(blocks,TransposedMat)));
 return Length(NullspaceMat(horiz));
end;;
RightFix:=function(g)
 local gens;
 gens:=Concatenation(List(Pcgs(g),x->ModMat(Image(pr1,x))-I));
 return Length(NullspaceMat(TransposedMat(gens)));
end;;
Print("FIX left ",List(Gs,LeftFix)," right ",List(Gs,RightFix)," orbits ",List(Gs,g->Length(OrbitsDomain(Image(pr1,g),S,OnRight))),"\n");;
# geometric fixed vectors in the augmentation submodule
Geom:=function(g)
 local gens,T,rows;
 gens:=GeneratorsOfGroup(Image(pr1,g));
 T:=List(gens,PermMat);
 rows:=Concatenation(List(T,t->List(U,u->u*t-u)));
 return Length(NullspaceMat(TransposedMat(rows)));
end;;
Print("FIX geom-on-U-images ",List(Gs,Geom),"\n");;
tc:=TwoCohomology(B,Lm);;
Zb:=BasisVectors(Basis(Source(tc.cohom)));;
nB:=Length(pc);;
SecE:=function(epc,b) local e; e:=ExponentsOfPcElement(pc,b); return Product([1..nB],i->epc[i]^e[i]); end;;
Lift:=function(E,X) local epc; epc:=Pcgs(E); return ClosureGroup(Subgroup(E,epc{[nB+1..nB+dL]}),List(GeneratorsOfGroup(X),x->SecE(epc,x))); end;;
Reset(GlobalMersenneTwister,4);;
found:=0;; t0:=Runtime();; tried:=0;;
while Runtime()-t0<150000 and found<3 do
  tried:=tried+1;
  c:=List(Zb,z->Random(F))*Zb;
  Ex:=Extension(B,Lm,c);
  de:=RankPGroup(Ex);
  dd:=List(Gs,X->RankPGroup(Lift(Ex,X)));
  if dd[2]=Maximum(dd[1],dd[3]) and de<>7 then
    found:=found+1;
    Print("FIX STRICT ",de," ",dd," Z ",List(Gs,X->Size(Centre(Lift(Ex,X)))),"\n");
  fi;
  if de=7 and dd[1]=dd[2] and dd[2]=dd[3] then
    Print("FIX D7-EQUAL-D ",List(Gs,X->Size(Centre(Lift(Ex,X)))),"\n");
  fi;
od;;
Print("FIX tried ",tried," strict found ",found,"\n");;
Print("FIX DONE\n");;
QUIT;
