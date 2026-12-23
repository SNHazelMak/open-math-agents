# Run from research/mo-163306. The tight quotient test is in index4.py.
SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
O6EqCheck := function(i)
  local p,m,n,d,g,j,ls,h,e,hm,hn,gs,bot,roots,inv,v,phi,groups,moved;
  Read(Concatenation("lean/L4b/yes_leaf_O6_plane_s1_eq/cand_",String(i),".g"));
  ls:=ValueGlobal(Concatenation("cand_",String(i),"Mark"))();
  p:=ls[1]; m:=ls[2]; n:=ls[3]; d:=Intersection(m,n); g:=Pcgs(p);
  gs:=List(ls[4],v->ClosureGroup(n,v));
  groups:=Concatenation([m,n],gs);
  Assert(0,Size(p)=16384 and IsCyclic(p/m) and IsElementaryAbelian(p/n)
     and Index(p,m)=4 and Index(p,n)=4 and Index(p,d)=16);
  e:=Subgroup(p,g{[7..14]});
  hm:=Subgroup(p,Concatenation(g{[7..14]},g{[1,2]}));
  hn:=Subgroup(p,Concatenation(g{[7..14]},g{[3,6]}));
  h:=Concatenation([hm,hn],List(ls[4],v->ClosureGroup(hn,v)));
  bot:=List([1..5],j->Centralizer(groups[j],h[j]));
  Assert(0,IsNormal(p,e) and IsAbelian(e) and
    ForAll([1..5],j->Size(h[j])*Size(bot[j])=Size(e)^2));
  Assert(0,Length(Set(bot{[3..5]}))=3 and Size(ClosureGroup(hm,d))=Size(m)
    and Index(hn,Intersection(hn,d))=2 and Index(d,e)=4);
  roots:=v->Number(v,j->Order(j)<=2);
  inv:=List(groups,EvInv);
  phi:=FrattiniSubgroup(n);
  moved:=List(ls[4],v->not IsSubset(phi,CommutatorSubgroup(d,Group(v))));
  Print("candidate ",i," d(P)=",RankPGroup(p)," D mod Phi(N) moved=",moved,"\n");
  Print("roots=",List(groups,roots)," bottom roots=",List(bot,roots),
    " top roots=",List(h,roots)," T=R? ",
    List([1..5],j->CommutatorSubgroup(bot[j],groups[j])=Centre(p)),"\n");
  Print("M,N diff=",Filtered([1..14],j->inv[1][j]<>inv[2][j]),
    " G diff=",List([[3,4],[3,5],[4,5]],v->Filtered([1..14],j->inv[v[1]][j]<>inv[v[2]][j])),
    " LCS=",List(inv,v->v[4])," involutions generate=",List(inv,v->v[11]),"\n");
  Print("Kernels' Phi ab=",List(inv{[1,2]},v->v[9])," abelianizations=",List(inv,v->v[2]),"\n");
end;;
for o6i in [8,9] do O6EqCheck(o6i); od;
QUIT;
