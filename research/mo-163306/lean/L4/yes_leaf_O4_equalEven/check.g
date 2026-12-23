SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
Read("lean/L4/yes_leaf_O4_equalEven/extension.g");;
# Every intermediate group contains the normal abelian module X.
EEWeight:=function(P,groups)
 local X,f,Q,sub,all,idx,T,A,ds,bad,eq,U,Y,g;
 X:=ModuleOfExtension(P); f:=NaturalHomomorphismByNormalSubgroup(P,X);
 Q:=Image(f); sub:=AllSubgroups(Q);
 g:=List(AsList(Q),q->Centralizer(X,PreImagesRepresentative(f,q)));
 all:=List(sub,A->List(GeneratorsOfGroup(A),z->Position(AsList(Q),z)));
 ds:=List([1..Length(sub)],i->Size(sub[i])*Size(Intersection(Concatenation([X],g{all[i]}))));
 bad:=Filtered([1..Length(sub)],i->ds[i]>Size(X));
 if Length(bad)>0 then Print("abnormal action ",Length(bad),"\n");return;fi;
 eq:=Filtered([1..Length(sub)],i->ds[i]=Size(X));
 Print("CD log2 [weight,H,K] ");
 for Y in groups do
  U:=Image(f,Y);
  A:=Filtered(eq,i->IsSubset(U,sub[i]));
  idx:=Maximum(List(A,i->Size(sub[i])));
  T:=PreImage(f,sub[First(A,i->Size(sub[i])=idx)]);
  Print([16,LogInt(Size(T),2),LogInt(Size(Centralizer(Y,T)),2)]," ");
 od; Print("\n");
end;;
EECheck:=function(kind,s)
 local f,P,g,m,n,a,d,j,X,G,all,inv;
 f:=EEFamily(kind);
 P:=EEBuild(f,s);g:=Pcgs(P);
 m:=EEMark(P,kind);n:=m[3];d:=Intersection(n,m[2]);
 Print("kind ",kind," s=",s," pc ",g,"\n");
 X:=Subgroup(P,g{[7..14]});
 Print("tails ",List([1..6],i->[g[i]^2,List([1..i-1],k->Comm(g[i],g[k]))]),"\n");
 Print("Omega ",List(m,x->Size(Omega(x,2,1)))," X<=Omega ",List(m,x->IsSubset(Omega(x,2,1),X)),
  " derived increments ",List([g[3],g[4],g[3]*g[4]],x->Index(DerivedSubgroup(ClosureGroup(n,x)),DerivedSubgroup(n))),"\n");
 G:=List([g[3],g[4],g[3]*g[4]],x->ClosureGroup(n,x));
 all:=Concatenation([P,d,m[2],n],G);
 Assert(0,IsNormal(P,m[2]) and IsNormal(P,n) and AbelianInvariants(P/m[2])=[4] and AbelianInvariants(P/n)=[2,2] and Size(P)=16*Size(d));
 Print("ab ",List(all,AbelianInvariants)," Z ",List(all,x->Size(Centre(x)))," derived ",List(all,x->Size(DerivedSubgroup(x)))," class ",List(all,NilpotencyClassOfGroup),"\n");
 EEWeight(P,all);
 inv:=List(all{[3..7]},EvInv);
 Print("MN breaks ",Filtered([1..14],i->inv[1][i]<>inv[2][i])," line breaks ",
 Filtered([1..14],i->Size(Set([3..5],j->inv[j][i]))>1)," involutions+1 ",List(all{[3..7]},x->Number(Elements(x),y->y^2=One(P))),"\n");
end;;
