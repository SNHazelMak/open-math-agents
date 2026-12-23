# Run GAP from research/mo-163306. The marked pairs need not attain the evaluator maximum.
SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
o6inspect := function(i)
  local v,p,m,n,d,a,g,l,gs,groups,tops,bots,r,roots,inv,phi,checks,epi,
        u,at,ss,weights,tests,h,j,k,elementary,els,fix;
  Read(Concatenation("lean/L5/yes_leaf_O6_plane_s1_eq/cand_",String(i),".g"));
  l:=ValueGlobal(Concatenation("cand_",String(i),"Mark"))();
  p:=l[1]; m:=l[2]; n:=l[3]; g:=Pcgs(p); d:=Intersection(m,n);
  gs:=List(l[4],v->ClosureGroup(n,v));
  groups:=Concatenation([m,n],gs);
  Assert(0,Size(p)=16384 and IsCyclic(p/m) and IsElementaryAbelian(p/n)
    and Index(p,m)=4 and Index(p,n)=4 and Index(p,d)=16);
  a:=Subgroup(p,g{[7..14]});
  Assert(0,IsNormal(p,a) and IsAbelian(a) and Centralizer(p,a)=a);
  epi:=NaturalHomomorphismByNormalSubgroup(p,a);
  ss:=AllSubgroups(Image(epi));
  els:=Elements(Image(epi));
  fix:=List(els,u->Filtered(Elements(a),h->Comm(h,PreImagesRepresentative(epi,u))=One(p)));
  weights:=List(ss,u->Size(u)*Length(Intersection(Concatenation([fix[1]],
    List(GeneratorsOfGroup(u),v->fix[Position(els,v)])))));
  Assert(0,Maximum(weights)=Size(a));
  at:=List(Filtered([1..Length(ss)],k->weights[k]=Size(a)),k->PreImage(epi,ss[k]));
  tests:=List(Concatenation(groups,[d]),h->Filtered(at,u->IsSubset(h,u)));
  tops:=List(tests,h->Group(Concatenation(List(h,GeneratorsOfGroup))));
  Assert(0,tops[6]=a and Size(ClosureGroup(tops[1],d))=Size(m)
    and ForAll([1..3],j->l[4][j] in tops[j+2]));
  if i in [6,7] then
    Assert(0,List(tops,Size)=[2048,2048,4096,4096,4096,256]
      and Index(tops[2],Intersection(tops[2],d))=4 and AbelianInvariants(tops[2]/a)=[2,4]);
  else
    Assert(0,List(tops,Size)=[1024,1024,2048,2048,2048,256]
      and Index(tops[2],Intersection(tops[2],d))=2 and IsElementaryAbelian(tops[2]/a));
  fi;
  bots:=List([1..5],j->Centralizer(groups[j],tops[j]));
  Assert(0,Length(Set(bots{[3..5]}))=3);
  elementary:=h->Omega(Centre(h),2,1);
  r:=elementary(p);
  roots:=v->Number(v,j->Order(j)<=2);
  inv:=List(groups,EvInv);
  phi:=FrattiniSubgroup(n);
  Print("cand ",i," rank=",RankPGroup(p)," CD verified ",Length(ss)," quotient subgroups; ",
    "elementary centres P,D,M,N,G=",List(Concatenation([p,d],groups),h->Size(elementary(h))),
    " moved D mod Phi(N)=",List(l[4],v->not IsSubset(phi,CommutatorSubgroup(d,Group(v)))),"\n");
  Print("roots=",List(groups,roots)," bottom roots=",List(bots,roots),
    " top roots=",List(tops,roots)," T=R? ",List([1..5],j->CommutatorSubgroup(bots[j],groups[j])=r),"\n");
  Print("T orders=",List([1..5],j->Size(CommutatorSubgroup(bots[j],groups[j]))),
    " M,N diff=",Filtered([1..14],j->inv[1][j]<>inv[2][j]),
    " G diff=",List([[3,4],[3,5],[4,5]],v->Filtered([1..14],j->inv[v[1]][j]<>inv[v[2]][j])),"\n");
  for j in [2,4,8,9,10,11,13] do Print(j,": ",List(inv,v->v[j]),"\n"); od;
end;;
