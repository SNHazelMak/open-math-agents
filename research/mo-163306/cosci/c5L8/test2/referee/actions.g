SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
BZ:=X->Omega(Centre(X),2,1);;
CheckActions:=function(orders,idxa,idxb)
 local y,g,s,w,pts,asperm,aut,ga,hyp,ts,a,b,ta,tb,autlift,ds,c,build,lines,i,hom,cyc,im,ab,ba,roots,l,r,gg,f;
 y:=AbelianGroup(orders); g:=GeneratorsOfGroup(y); w:=BZ(y); pts:=AsList(w);
 Assert(0,List(g,Order)=orders);
 s:=List(g,r->r^(Order(r)/2));
 asperm:=f->PermList(List(pts,x->Position(pts,f(x))));
 aut:=AutomorphismGroup(y);
 ga:=Group(List(GeneratorsOfGroup(aut),a->asperm(x->Image(a,x))));
 hyp:=i->Set(AsList(Subgroup(y,s{Difference([1..4],[i])})),x->Position(pts,x));
 ts:=h->Filtered(pts,z->Position(pts,z) in h and asperm(function(x)
  if Position(pts,x) in h then return x; fi; return x*z;
 end) in ga);
 a:=hyp(idxa); b:=hyp(idxb); ta:=ts(a); tb:=ts(b);
 Assert(0,not b in Orbit(ga,a,OnSets) and Size(ta)>=2 and Size(tb)>=4);
 ab:=ForAny(ta,z->not Position(pts,z) in b);
 ba:=ForAny(tb,z->not Position(pts,z) in a);
 Assert(0,not (ab and ba));
 if ab then Assert(0,IsSubset(ta,tb) and Size(ta)>Size(tb)); fi;
 if ba then Assert(0,IsSubset(tb,ta) and Size(tb)>Size(ta)); fi;
 ds:=[s[idxb+1],s[idxb+2],s[idxb+1]*s[idxb+2]];
 Assert(0,IsSubset(tb,ds));
 roots:=List([idxb+1,idxb+2],i->g[i]^(orders[i]/orders[idxb]));
 Add(roots,roots[1]*roots[2]);
 autlift:=function(i)
  local gg,f; gg:=ShallowCopy(g);
  gg[idxb]:=gg[idxb]^-1*roots[i];
  f:=GroupHomomorphismByImages(y,y,g,gg);
  Assert(0,IsBijective(f) and Order(f)=2 and Image(f,s[idxb])=s[idxb]*ds[i]);
  return f;
 end;
 c:=CyclicGroup(2);
 build:=function(f)
  local e,act;
  act:=GroupHomomorphismByImages(c,Group(f),GeneratorsOfGroup(c),[f]);
  e:=SemidirectProduct(c,act,y);
  Assert(0,BZ(e)=Image(Embedding(e,2),Subgroup(y,pts{b})));
  return e;
 end;
 lines:=List([1..3],i->build(autlift(i)));
 for i in [1,2] do
  gg:=ShallowCopy(g);
  if i=1 then gg[idxb+1]:=g[idxb+2]; gg[idxb+2]:=g[idxb+1];
  else gg[idxb+2]:=g[idxb+1]*g[idxb+2]; fi;
  cyc:=GroupHomomorphismByImages(y,y,g,gg);
  Assert(0,IsBijective(cyc));
  l:=lines[i]; r:=lines[i+1];
  im:=Concatenation(List(g,x->Image(Embedding(r,2),Image(cyc,x))),[Image(Embedding(r,1),GeneratorsOfGroup(c)[1])]);
  hom:=GroupHomomorphismByImages(l,r,Concatenation(List(g,x->Image(Embedding(l,2),x)),[Image(Embedding(l,1),GeneratorsOfGroup(c)[1])]),im);
  Assert(0,hom<>fail and IsBijective(hom) and Image(hom,BZ(l))=BZ(r));
 od;
 Print(orders," |Gamma|=",Size(ga)," |T(A)|,|T(B)|=",[Size(ta),Size(tb)]," arrows=",[ab,ba]," extension orders=",List(lines,Size),"\n");
end;;
CheckActions([2,4,4,8],2,1);
CheckActions([2,4,8,8],1,2);
QUIT;
