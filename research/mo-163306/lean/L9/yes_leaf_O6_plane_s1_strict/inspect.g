# From the problem directory: read evaluate.g and a candidate, call L9Check on its marking.
L9Check:=function(d)
  local p,m,n,g,G,X,v,i,j,q,z,stats,bad,lines;
  p:=d[1]; m:=d[2]; n:=d[3];
  lines:=List(d[4],g->ClosureGroup(n,g));
  X:=Concatenation([m,n],lines);
  Print("P ",Size(p)," ab ",AbelianInvariants(p)," M,N normal ",List([m,n],h->IsNormal(p,h)),
    " quotients ",List([m,n,Intersection(m,n)],h->AbelianInvariants(p/h)),"\n");
  Print("faithful ",List(lines,G->Index(CommutatorSubgroup(n,G),DerivedSubgroup(n))),
    " C_P(N)=Z(N) ",Centralizer(p,n)=Centre(n),"\n");
  v:=List(X,EvInv);
  Print("roots ",List(X,h->Number(AsList(h),x->Order(x)<=2))," d ",List(v,v->v[7]),
      " derived ",List(v,v->v[8])," Omega ",List(v,v->v[11]),"\n");
  for i in [[1,2],[3,4],[3,5],[4,5]] do
    bad:=Filtered([1..14],j->v[i[1]][j]<>v[i[2]][j]);
    Print(i," mismatched EvInv ",bad,"\n");
  od;
  Print("root totals by order ",List(X,h->Collected(List(AsList(h),Order))),"\n");
  Print("centres ",List(X,h->GeneratorsOfGroup(Centre(h))),"\n");
  Print("class data ",List(v,v->v[14]),"\n");
end;
