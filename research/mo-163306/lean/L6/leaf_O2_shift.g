SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
O2Shift:=function()
  local a,r,E,T,es,pr,k,P,copy,L,X,Y,Z,S,U,j,targets,alpha,tuples,
     e0,e1,Ym,Zm,full,mm,W,H,ext,count,I,v,K,B,FullFlag;
  a:=GeneratorsOfGroup(FreeGroup(5));
  r:=SingleCollector(a,2);
  SetConjugate(r,3,1,a[3]*a[5]);SetConjugate(r,4,2,a[4]*a[5]);
  E:=GroupByRws(r);a:=AsList(Pcgs(E));T:=Subgroup(E,a{[3..5]});
  es:=Filtered(AllSubgroups(E),I->Size(I)=8 and IsElementaryAbelian(I));
  Assert(0,Size(Centre(E))=2 and Size(E)=32 and Length(es)=6);
  for k in [1,2,3] do
    P:=DirectProduct(List([0..k],i->E));
    copy:=function(i,H) return Image(Embedding(P,i+1),H);end;
    L:=function(i,li) return List(li,j->Image(Embedding(P,i+1),a[j]));end;
    X:=Subgroup(P,Concatenation(L(0,[3..5]),L(k,[3..5]),
          Concatenation(List([1..k-1],i->L(i,[1..5])))));
    Y:=ClosureGroup(X,copy(0,E));Z:=ClosureGroup(X,copy(k,E));
    W:=Centre(X);
    Ym:=List(Tuples(es,k),li->Subgroup(P,Concatenation(Concatenation(List([1..k],
      i->GeneratorsOfGroup(copy(i-1,li[i])))),L(k,[3..5]))));
    Zm:=List(Tuples(es,k),li->Subgroup(P,Concatenation(Concatenation(List([1..k],
      i->GeneratorsOfGroup(copy(i,li[i])))),L(0,[3..5]))));
    Assert(0,ForAll(Concatenation(Ym,Zm),I->Size(I)=8^(k+1) and
                    IsElementaryAbelian(I)));
    for ext in [false,true] do
      targets:=Concatenation(Concatenation(List([0..k-1],i->L(i+1,[1..5]))),L(0,[3..5]));
      if ext then targets{[5*k-4..5*k]}:=L(k,[3,2,1,4,5]);fi;
      alpha:=GroupHomomorphismByImages(Y,Z,
        Concatenation(Concatenation(List([0..k-1],i->L(i,[1..5]))),L(k,[3..5])),targets);
      Assert(0,alpha<>fail and IsBijective(alpha));
      S:=W; H:=Z; U:=X;count:=[];
      for j in [1..k] do
        S:=Image(alpha,S);
        Assert(0,IsSubgroup(H,S) and Index(H,Centralizer(H,S))=4);
        mm:=Filtered(Zm,I->IsSubgroup(H,I));
        Assert(0,ForAny(mm,I->ClosureGroup(X,I)=Z));
        Assert(0,ForAny(mm,I->Index(I,Centralizer(I,S))=4));
        Add(count,Length(mm));
        if j<k then
          Assert(0,IsSubgroup(U,S));
          for I in mm do
            B:=ClosureGroup(Centralizer(I,S),S);
            Assert(0,Size(B)=Size(I) and IsElementaryAbelian(B) and
                     ClosureGroup(B,X)=ClosureGroup(I,X));
          od;
          H:=Centralizer(H,S);U:=Intersection(H,X);
        else
          Assert(0,(not IsSubgroup(X,S))=ext);
          if ext then
            v:=First(Elements(S),a->not a in X);
            I:=First(mm,I->Index(ClosureGroup(I,X),X)=2 and
                           not v in ClosureGroup(I,X));
            B:=ClosureGroup(Centralizer(I,v),v);
            Assert(0,Size(B)=Size(I) and IsElementaryAbelian(B) and
                     ClosureGroup(B,X)=Z);
          fi;
        fi;
      od;
      Print("length,exit,maximum counts ",[k,ext,count],"\n");
    od;
  od;
end;;
O2Shift();
QUIT;
