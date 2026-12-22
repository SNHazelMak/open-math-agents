H4Module:=function(P,k)
 return GModuleByMats(List(Pcgs(P),x->IdentityMat(k,GF(2))),GF(2));
end;;
H4Univ:=function(P)
 local c,h,t,e,n,b;
 c:=TwoCohomology(P,H4Module(P,1));
 h:=Dimension(Range(c.cohom));
 t:=List(Basis(Range(c.cohom)),v->PreImagesRepresentative(c.cohom,v));
 e:=Extension(P,H4Module(P,h),Concatenation(TransposedMat(t)));
 n:=Length(Pcgs(P));
 b:=GroupHomomorphismByImages(e,P,Pcgs(e),Concatenation(AsList(Pcgs(P)),List([1..h],x->One(P))));
 Assert(0,b<>fail and Kernel(b)=ModuleOfExtension(e) and Size(e)=2^h*Size(P));
 return rec(P:=P,h:=h,tail:=t,E:=e,onto:=b,A:=Kernel(b),co:=c);
end;;
H4Coord:=function(e,T)
 return List(Pcgs(T),x->ExponentsOfPcElement(Pcgs(e.E),x){[Length(Pcgs(e.P))+1..Length(Pcgs(e.E))]}*Z(2));
end;;
H4Stem:=function(e,U)
 local T;
 T:=Intersection(e.A,DerivedSubgroup(PreImage(e.onto,U)));
 return H4Coord(e,T);
end;;
H4Dim:=function(a)
 if a=[] then return 0;fi;
 return RankMat(a);
end;;
H4Check:=function(dt)
 local Q,L,e,S,M,N,sub,tup,g,i,X,Y,Z,rows,r,m0,n0,exc;
 Q:=SmallGroup(dt[1][1],dt[1][2]); L:=EvTriples(Q); e:=H4Univ(Q);
 S:=EvKernelsToC4(Q); rows:=[];
 for tup in dt do
  M:=S[tup[3]]; N:=First(L[2],j->j[2]=tup[4])[1];
  m0:=H4Stem(e,M);n0:=H4Stem(e,N);
  X:=H4Dim(m0); Y:=H4Dim(n0); Z:=H4Dim(Concatenation(m0,n0));
  r:=2^e.h-2^(e.h-X)-2^(e.h-Y)+2^(e.h-Z);
  Add(rows,[e.h,X,Y,Z,r]);
 od;
 Print("ID ",dt[1][2]," [h,m,n,join,allowed] ",Collected(rows),"\n");
 return rows;
end;;
