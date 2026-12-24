SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
O6EqSquare := function()
  local f,V,id,add,im,fix,total,model,u,i,p,q,v,z,d,ux,t,x,y,a,
     groups,coll,idx,bt,delta,otherline,atoms,r,s,m,lin,pre,src,tar;
  f:=GF(2); V:=GF(2)^7; id:=IdentityMat(7,f);
  d:=id[1]; v:=id[2]; z:=id[3]; u:=id[4]; i:=id[5]; p:=id[6]; q:=id[7];
  add:=function(ls) local mat,k; mat:=MutableCopyMat(id);
    for k in ls do mat[k[1]]:=mat[k[1]]+k[2]; od; return Immutable(mat); end;
  im:=function(w,g) return Subspace(V,List(Basis(w),j->j*(g-id))); end;
  fix:=g->Subspace(V,NullspaceMat(g-id));
  total:=[0,0]; groups:=[];
  for model in [1,2] do
    for r in Elements(Subspace(V,[d,v,z])) do
      for s in Elements(Subspace(V,[d,v,z])) do
        for m in Elements(Subspace(V,[d,v,z])) do
          if model=1 then
            x:=add([[6,d],[7,v]]); t:=add([[4,d],[5,r],[6,u+s],[7,m]]);
          else
            x:=add([[6,u],[7,d]]); t:=add([[4,d],[5,r],[6,q+s],[7,v]]);
          fi;
          y:=add([[5,z],[6,m]]);
          coll:=Group(x,y); groups:=Union(groups,[Size(Group(x,y,t))]);
          Assert(0,Size(coll)=4 and Order(t)=4 and x*t=t*x and y*t=t*y);
          ux:=Intersection(fix(x),fix(y)); idx:=fix(x); delta:=im(ux,t);
          Assert(0,Dimension(ux)=4 and Dimension(idx)=5 and Dimension(delta)=1);
          Assert(0,im(V,x)<>im(V,y) and not z in im(V,x));
          Assert(0,Filtered(Elements(coll),g->g<>id and not z in im(V,g))=[x]);
          atoms:=Filtered([t^2,t^2*x],g->Dimension(im(V,g))=1);
          Assert(0,Length(atoms)>0);
          for a in atoms do
            otherline:=im(fix(a),x);
            Assert(0,Dimension(otherline)=1 and delta in [im(V,a),otherline]);
            total[model]:=total[model]+1;
          od;
        od;
      od;
    od;
  od;
  Print("E2b-small square tests: group orders ",groups,
        "; trivial/nontrivial quotient action atom counts ",total,"\n");
  tar:=add([[6,d],[7,v]]); bt:=add([[5,z],[6,d]]);
  pre:=0;
  for lin in Elements(GL(2,2)) do
    src:=List(lin,j->tar^Int(j[1])*bt^Int(j[2]));
    Assert(0,im(fix(tar),bt)=im(fix(tar),First(Elements(Group(src)),g->not g in Group(tar))));
    pre:=pre+1;
  od;
  Print("Klein-four action basis changes: ",pre,"\n");
end;;
O6EqSquare();
O6EqGood := function()
  local f,V,T,id,base,ext,test,d,e,h,k,groups,counts,scan,out,acts;
  f:=GF(2); V:=GF(2)^3; T:=GF(2)^4; id:=IdentityMat(4,f);
  test:=function(rows)
    local good,i,img,ker,s,vec;
    good:=[];
    for i in Elements(GF(2)^Length(rows[1])) do
      img:=List(rows,x->i*x);
      if RankMat(img)<>1 then continue; fi;
      vec:=First(img,x->not IsZero(x));
      ker:=NullspaceMat(img);
      s:=List(ker,x->Sum([1..Length(rows)],j->x[j]*rows[j]));
      if not vec in Subspace(T,Concatenation(s)) then AddSet(good,vec); fi;
    od;
    return good;
  end;
  counts:=[0,0,0]; groups:=[];
  for d in Filtered(Elements(GF(2)^2),x->not IsZero(x)) do
    for e in Filtered(Elements(GF(2)^2),x->not IsZero(x)) do
      for k in [1..8] do
        base:=[List(d,x->x*id[1]),List(e,x->x*id[2]),
               [Elements(V)[k]*id{[1..3]},id[3]]];
        scan:=test(base);
        Assert(0,not id[1]+id[2] in scan);
        for h in Filtered(Elements(V),x->not IsZero(x)) do
          ext:=List([1..3],j->Concatenation(base[j],[h[j]*id[4]]));
          acts:=List(ext,r->IdentityMat(7,f)+
            Sum([1..3],j->TransposedMat([IdentityMat(7,f)[4+j]])*
              [Concatenation(r[j],[Zero(f),Zero(f),Zero(f)])]));
          AddSet(groups,Size(Group(acts)));
          out:=test(ext);
          Assert(0,id[4] in out and Filtered(out,v->IsZero(v[4]))=scan);
          counts[1]:=counts[1]+1;
          if Length(scan)>0 then counts[2]:=counts[2]+1; fi;
          if id[1] in scan and id[2] in scan then counts[3]:=counts[3]+1; fi;
        od;
      od;
    od;
  od;
  Print("Good-colour tests [extensions, old good, both axes good] ",counts,
        " action group sizes ",groups,"\n");
end;;
O6EqGood();
O6EqRoot:=function()
  local f,a,x,i,p,q,v,w,n,b,c,pair,good,base,test;
  f:=GF(2); a:=AbelianGroup([4,4,4,4,2,2]); x:=GeneratorsOfGroup(a);
  i:=Group(x[1],x[2],x[3]^2,x[4]^2);
  b:=ClosureGroup(i,Group(x[3],x[5]));
  c:=ClosureGroup(i,Group(x[4],x[6]));
  Assert(0,Size(Intersection(b,c))=Size(i) and
           Size(FrattiniSubgroup(a))=4*Size(FrattiniSubgroup(i)));
  Assert(0,Omega(a,2,1)=ClosureGroup(Omega(i,2,1),Group(x[5],x[6])));
  base:=Filtered(Elements(GF(2)^2),j->not IsZero(j)); n:=0;
  for pair in Tuples(base,2) do
    if RankMat(pair)<>2 then continue; fi;
    for w in Elements(GF(2)^2) do
      test:=[];
      for p in [1..2] do
        v:=ShallowCopy(x);
        for q in [1..2] do
          v[q]:=x[q]*x[p]^(2*Int(pair[p][q]));
        od;
        v[3]:=x[3]*x[p]^(2*Int(w[p]))*x[4]^2;
        Add(test,GroupHomomorphismByImages(a,a,x,v));
      od;
      Assert(0,ForAll(test,g->IsBijective(g) and Order(g)=2));
      good:=Filtered(Elements(i),j->ForAll(test,g->Image(g,x[3]*j)=x[3]*j*x[4]^2));
      Assert(0,Length(good)=Size(Omega(i,2,1)));
      n:=n+1;
    od;
  od;
  Print("Order ",Size(a)," non-elementary root/adjustment models: ",n,"\n");
end;;
O6EqRoot();
O6EqRestricted := function()
  local f,r,id,forms,outputs,generators,group,counts,all,nz,mat,i;
  f:=GF(2); id:=IdentityMat(5,f); outputs:=[id[1],id[2],id[1]+id[2]];
  counts:=[0,0,0,0]; all:=0;
  for forms in Tuples(Elements(GF(2)^3),3) do
    nz:=Filtered([1..3],i->not IsZero(forms[i]));
    if IsEmpty(nz) then counts[1]:=counts[1]+1; continue; fi;
    generators:=[];
    for i in nz do
      mat:=MutableCopyMat(id);
      mat{[3..5]}:=mat{[3..5]}+TransposedMat([forms[i]])*[outputs[i]];
      Add(generators,Immutable(mat));
    od;
    group:=Group(generators); all:=all+1;
    r:=RankMat(forms);
    if Size(group)>2^r then continue; fi;
    Assert(0,r=Length(nz) and Size(group)=2^r);
    counts[r+1]:=counts[r+1]+1;
  od;
  Print("Restriction test (nonzero triples, survivors by rank incl zero): ",
        all," ",counts,"\n");
end;;
O6EqRestricted();
O6EqFlag:=function()
  local f,id,plane,stats,counts,a,h,k,aa,x,y,v,pi,b,
    vectors,pair,diff,act,acts,r,rankfour,evals;
  f:=GF(2); id:=IdentityMat(4,f); b:=id[1]; pi:=id[2];
  plane:=Subspace(GF(2)^4,[b,pi]); vectors:=Elements(GF(2)^4);
  stats:=[0,0]; counts:=[0,0,0];
  acts:=[];
  for a in Tuples([Zero(f),One(f)],4) do
    act:=IdentityMat(3,f)+[[0,0,0],[a[1],0,0],[a[2],a[3],0]]*One(f);
    if Order(act)<=2 and (not IsOne(act) or not IsZero(a[4])) then
      Add(acts,[act,a[4]]);
    fi;
  od;
  for h in vectors do
    x:=[Zero(b),b,h];
    if RankMat(x)<2 then continue; fi;
    for pair in Tuples(vectors,2) do
      y:=[pi,pair[1],pair[2]];
      if RankMat(y)<2 or RankMat(x+y)<2 then continue; fi;
      for aa in acts do
        diff:=Concatenation(aa[1]*x+x,aa[1]*(y+aa[2]*x)+y);
        if RankMat(diff)>1 then continue; fi;
        Assert(0,RankMat(diff)=1);
        Assert(0,ForAll(diff,v->v in plane));
        stats[1+Int(aa[2])]:=stats[1+Int(aa[2])]+1;
      od;
    od;
  od;
  id:=IdentityMat(5,f); vectors:=Elements(GF(2)^5); rankfour:=0;
  x:=[Zero(id[1]),id[1],id[2]];
  for pair in Tuples(vectors,2) do
    y:=[id[3],pair[1],pair[2]];
    if RankMat(y)<2 or RankMat(x+y)<2 then continue; fi;
    r:=RankMat(Concatenation(x,y)); counts[r-2]:=counts[r-2]+1;
    if r=5 then
      for v in Elements(GF(2)^3) do
        if RankMat([v*x,v*y])=1 then
          Assert(0,IsZero(v*x) and v*y=id[3]);
        fi;
      od;
    fi;
    if r=4 then
      evals:=Filtered(Elements(GF(2)^3),v->RankMat([v*x,v*y])=1);
      for v in Filtered(evals,w->not IsZero(w*x)) do
        if IsZero(v*y) then k:=y; else k:=x+y; fi;
        Assert(0,IsZero(v*k) and RankMat(k)=2 and RankMat(k+x)=3);
        Assert(0,Length(evals)=2);
        rankfour:=rankfour+1;
      od;
    fi;
  od;
  Print("Flag actions (fixed/moving X): ",stats,"; codomain ranks 3-5: ",counts,
        "; rank-four second evaluations ",rankfour,"\n");
end;;
O6EqFlag();
O6EqCyclic:=function()
  local v,out,s,r,k,d,z,a,t,twist,ids,n,stab,act,w,sub;
  v:=AbelianGroup([4,2]); out:=AbelianGroup([4,2,2]);
  ids:=GeneratorsOfGroup(v); s:=ids[2]; r:=ids[1]^2;
  k:=GeneratorsOfGroup(out)[1]; d:=GeneratorsOfGroup(out)[2]; z:=GeneratorsOfGroup(out)[3];
  a:=GroupHomomorphismByImages(v,out,ids,[k,One(out)]);
  t:=GroupHomomorphismByImages(v,out,ids,[d,z]);
  twist:=GroupHomomorphismByImages(v,out,ids,[k*d,z]);
  Assert(0,List([a,t,twist],h->Size(Image(h)))=[4,4,8]);
  Assert(0,Kernel(a)=Group(s) and Kernel(t)=Group(r));
  n:=0; stab:=0;
  for act in Elements(AutomorphismGroup(v)) do
    if Image(act,s)<>s then continue; fi;
    for sub in Filtered(AllSubgroups(v),h->Size(h)=4 and Image(act,h)=h) do
      n:=n+1;
      if IsCyclic(sub) then
        w:=First(Elements(sub),j->Order(j)=4);
        Assert(0,Image(act,w) in [w,w^-1]); stab:=stab+1;
      else
        Assert(0,Set(List([a,t,twist],h->Size(Image(h,sub))))=[2,4]);
        for w in Filtered(Elements(v),j->Order(j)=4) do
          if not Image(act,w) in [w,w^-1] then
            Assert(0,Image(t,Image(act,w)*w^-1)=Image(t,s));
          fi;
        od;
      fi;
    od;
  od;
  Print("C4 x C2 cyclic-image flags: ",n," (cyclic ",stab,")\n");
end;;
O6EqCyclic();
O6EqFull:=function()
  local q,alpha,s,d,i,g,base,acts,half,pair,n,twice,test,prod;
  q:=AbelianGroup([4,2]); g:=GeneratorsOfGroup(q);
  base:=Group(g[2]); half:=Group(g[1]^2,g[2]);
  acts:=Filtered(AllSubgroups(q),h->Index(q,h)=2 and h<>half);
  Assert(0,Length(acts)=2 and ForAll(acts,h->IsCyclic(h) and
    Intersection(h,half)=Group(g[1]^2)));
  Assert(0,Number(AllSubgroups(half),h->Size(h)=2 and h<>base)=2);
  n:=0;
  for alpha in [[2,2,2],[4,2],[4,4]] do
    i:=AbelianGroup(alpha); d:=DirectProduct(i,AbelianGroup([2]));
    g:=GeneratorsOfGroup(d); s:=Last(g); twice:=Group(List(GeneratorsOfGroup(i),x->Image(Embedding(d,1),x^2)));
    for test in Filtered(Elements(Image(Embedding(d,1))),x->Order(x)=2) do
      prod:=GroupHomomorphismByImages(d,d,g,Concatenation(g{[1..Length(g)-1]},[s*test]));
      for pair in Elements(d) do
        Assert(0,pair*Image(prod,pair) in ClosureGroup(twice,test));
        n:=n+1;
      od;
    od;
  od;
  Print("Full projection: cyclic coatoms ",Length(acts),"; norm checks ",n,"\n");
end;;
O6EqFull();
QUIT;
