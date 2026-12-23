SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
O4Base:="lean/L2/yes_leaf_O4/";;

# For normal X, the extrema in X are P-normal and mutual centralizers.
# Their ambient centralizers are intersections of normal cores of
# element centralizers, as in c4/test1/normal.g.
O4Polar:=function(P)
 local els,c,L,S,g,s,dual;
 els:=AsSSortedList(P);
 S:=Set(ConjugacyClasses(P),cl->BlistList(els,AsList(Core(P,Centralizer(P,Representative(cl))))));
 L:=[BlistList(els,els)];
 for c in S do L:=Union(L,List(L,x->IntersectionBlist(x,c)));od;
 dual:=List(L,x->BlistList(els,AsList(Centralizer(P,Subgroup(P,ListBlist(els,x))))));
 return function(X)
   local b,p,h,m,w,v;
   b:=BlistList(els,AsList(X));
   p:=List([1..Length(L)],i->[IntersectionBlist(b,L[i]),IntersectionBlist(b,dual[i])]);
   w:=List(p,a->SizeBlist(a[1])*SizeBlist(a[2]));m:=Maximum(w);
   v:=Filtered([1..Length(p)],i->w[i]=m); SortBy(v,i->SizeBlist(p[i][1]));
   h:=p[Last(v)];
   return [LogInt(m,2),Subgroup(P,ListBlist(els,h[1])),Subgroup(P,ListBlist(els,h[2]))];
 end;
end;;

O4StemMark:=function(P)
 local a;
 a:=Pcgs(P);
 return [P,Subgroup(P,a{Difference([1..Length(a)],[3,9])}),Subgroup(P,a{[3..Length(a)]})];
end;;
O4Inspect:=function(mark)
 local P,M,N,D,X,G,cd,b,r,Zs,f,s,c,h,v,i,k,inv,m,g,u,w;
 P:=mark[1];M:=mark[2];N:=mark[3];D:=Intersection(M,N);
 Assert(0,IsNormal(P,M) and IsNormal(P,N) and AbelianInvariants(P/M)=[4] and AbelianInvariants(P/N)=[2,2] and Size(P)=16*Size(D));
 G:=Filtered(MaximalSubgroups(P),x->IsSubset(x,N));
 X:=Concatenation([P,D,M,N],G); Zs:=List(X,x->Omega(Centre(x),2,1));
 Print("order ",Size(P)," ab ",AbelianInvariants(P)," [P,D,M,N,lines] centre ranks ",List(Zs,Size),
 " U,W in D ", List([3,4],i->IsSubset(D,Zs[i]))," derived ",List(X,x->Size(DerivedSubgroup(x))),
 " class ",List(X,NilpotencyClassOfGroup),"\n");
 cd:=O4Polar(P); c:=List(X,cd);
 Print("CD log2 [weight,H,K] ",List(c,p->[p[1],LogInt(Size(p[2]),2),LogInt(Size(p[3]),2)]),
 " H=HN ",List([5..7],i->c[i][2]=c[4][2])," image(HM,HN,KM,KN) ",List([c[3][2],c[4][2],c[3][3],c[4][3]],x->Index(x,Intersection(D,x))),"\n");
 inv:=List(X{[3..7]},EvInv);m:=EvMatch(inv[1],inv[2]);
 g:=(EvMatch(inv[3],inv[4])+EvMatch(inv[4],inv[5])+EvMatch(inv[5],inv[3]))/3;
 Print("marked raw ",Float(10+45*(m+g))," MN breaks ",Filtered([1..14],i->inv[1][i]<>inv[2][i])," line breaks ",
 Filtered([1..14],i->Size(Set([3..5],j->inv[j][i]))>1)," involutions+1 ",List(X{[3..7]},x->Number(Elements(x),y->y^2=One(P))),"\n");
 Print("ab ",List(X{[3..7]},AbelianInvariants)," z ",List(X{[3..7]},x->AbelianInvariants(Centre(x)))," d[M,N]common ",Size(Intersection(DerivedSubgroup(M),DerivedSubgroup(N))),"\n");
 return c;
end;;
