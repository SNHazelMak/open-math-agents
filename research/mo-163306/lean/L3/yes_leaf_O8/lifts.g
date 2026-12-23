# Restrict the universal central extension of stem to the two kernels.
SizeScreen([4000,24]);;
Read("../../../cosci/c1/test1/cand_stem.g");;
Read("../../../evolve/evaluate.g");;
Read("../../../cosci/c1/test1/coho.g");;
Read("../../../cosci/c1/test1/linear.g");;
O8lift:=function()
 local P,g,M,N,phi,e,S,T,B,c,v,h,q,G,inv,score,top,seen,inj;
 P:=Candidate();g:=Pcgs(P);
 M:=Subgroup(P,g{[1,2,4,5,6,7,8,10,11,12]}); N:=Subgroup(P,g{[3..12]});
 phi:=GroupHomomorphismByImages(M,N,g{[1,2,4,5,6,7,8,10,11,12]},g{[3,4,6,5,9,8,7,11,10,12]});
 Assert(0,phi<>fail and IsBijective(phi));
 e:=H4Univ(P);
 S:=H4Restrict(e,M,IdentityMapping(M)); T:=H4Restrict(e,M,phi);
 B:=NullspaceMat(S-T); Print("compatible dim ",Length(B),"\n");
 top:=-1; seen:=[];
 for c in AsList(VectorSpace(GF(2),B)) do
  if IsZero(c) then continue; fi;
  v:=c*e.tail; q:=Extension(P,H4Module(P,1),v); h:=Pcgs(q);
  inj:=GroupHomomorphismByImages(q,P,h,Concatenation(AsList(g),[One(P)]));
  Assert(0,inj<>fail);
  G:=List([g[1],g[2],g[1]*g[2]],y->PreImage(inj,ClosureGroup(N,y)));
  inv:=List(G,EvInv);
  score:=Sum([[1,2],[1,3],[2,3]],pair->EvMatch(inv[pair[1]],inv[pair[2]]))/3;
  Add(seen,score);
  if score>top then
   top:=score; Print("TAIL ",Positions(v,One(GF(2)))," score ",Float(55+45*score)," centres ",List(inv,x->x[3])," omega ",List(inv,x->x[11])," diff ",List([[1,2],[1,3],[2,3]],pair->Filtered([1..14],i->inv[pair[1]][i]<>inv[pair[2]][i])),"\n");
  fi;
  if score=1 then Print("TEST EXACT ",Positions(v,One(GF(2))),"\n"); break;fi;
 od;
 Print("counts ",Collected(seen),"\n");
end;;
O8lift();;
QUIT;
