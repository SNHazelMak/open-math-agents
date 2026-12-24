SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Screen of Lemma 2 (R-descent) and the orientation dichotomy on Case-2 markings (P,M,N), M~N, non-escaping, r=d=1.
# Usage: set ORD and RANGE before reading.
F:=GF(2);;
Om1Z:=G->Omega(Centre(G),2,1);;
Vec:=function(W,x) local pc; pc:=Pcgs(W); return List(ExponentsOfPcElement(pc,x),e->e*One(F)); end;;
Canon:=function(B) local s; s:=MutableCopyMat(B); TriangulizeMat(s); return List(s,ShallowCopy); end;;
InSpan:=function(v,B) if Length(B)=0 then return IsZero(v); fi; return RankMat(Concatenation(B,[v]))=RankMat(B); end;;
SubVecs:=function(W,X) return Canon(List(Pcgs(X),x->Vec(W,x))); end;;
stats:=rec(markings:=0,r1d1:=0,conj:=0,descentOK:=0,descentFail:=0,arrowAB:=0,arrowBA:=0,none:=0,both:=0,zInZ:=0,lemmaFail:=0,rd:=[]);;
Run:=function(ORD,RANGE)
 local i,p,nn,Ns,Ms,n,m,d,U,W,R,r,dd,gv,Wv,t,u,z,Z,f,A,aut,mats,gam,pcW,I,hypsOf,BB,AA,orbA,orbB,TB,TA,act,arAB,arBA,img,g,e,H,T,TT,Bv,Av,tr,j,mv,w,o,w0;
 for i in RANGE do
  p:=SmallGroup(ORD,i);
  if IsAbelian(p) then continue; fi;
  nn:=NormalSubgroups(p);
  Ns:=Filtered(nn,x->Index(p,x)=4 and IsElementaryAbelian(p/x));
  Ms:=Filtered(nn,x->Index(p,x)=4 and IsCyclic(p/x));
  for n in Ns do for m in Ms do
   if Size(ClosureGroup(m,n))<>ORD then continue; fi;
   if IdGroup(m)<>IdGroup(n) then continue; fi;
   f:=IsomorphismGroups(m,n); if f=fail then continue; fi;
   stats.markings:=stats.markings+1;
   d:=Intersection(m,n); U:=Om1Z(m); W:=Om1Z(n); R:=Intersection(Om1Z(p),W);
   if not IsSubset(d,W) then Add(stats.rd,"esc"); continue; fi;
   r:=Log(Index(W,R),2);
   gv:=Filtered(nn,x->Index(p,x)=2 and IsSubset(x,n));
   Wv:=List(gv,x->Intersection(W,Centre(x)));
   Add(stats.rd,[r,List(Wv,x->Log(Index(W,x),2))]);
   if r<>1 then continue; fi;
   if ForAny(Wv,x->Index(W,x)<>2) then continue; fi;
   stats.r1d1:=stats.r1d1+1;
   # linear data on W
   pcW:=Pcgs(W); I:=IdentityMat(Length(pcW),F);
   aut:=AutomorphismGroup(n);
   mats:=List(GeneratorsOfGroup(aut),a->List(pcW,x->Vec(W,Image(a,x))));
   gam:=Group(Concatenation(mats,[I]));
   BB:=SubVecs(W,R); A:=Image(f,R); AA:=SubVecs(W,A);
   act:=function(B,g) return Canon(B*g); end;
   orbB:=Orbit(gam,BB,act);
   if AA in orbB then
     stats.conj:=stats.conj+1;
     # Lemma 2 screen: some f' with f'(R)=R; then M/R ~ N/R and G_v/R pairwise ~
     if IdGroup(m/R)=IdGroup(n/R) and IsomorphismGroups(m/R,n/R)<>fail then stats.descentOK:=stats.descentOK+1;
     else stats.descentFail:=stats.descentFail+1; Print("DESCENT FAIL ",[ORD,i],"\n"); fi;
     continue;
   fi;
   orbA:=Orbit(gam,AA,act);
   # transvection directions per hyperplane
   TT:=function(H) local res; res:=[];
     for g in AsList(gam) do e:=g-I; if RankMat(e)=1 and Canon(NullspaceMat(e))=H then Add(res,First(e,x->not IsZero(x))); fi; od;
     return res; end;
   TB:=TT(BB); TA:=TT(AA);
   arAB:=ForAny(orbA,H->ForAny(orbB,K->ForAny(TT(H),a->not InSpan(a,K))));
   arBA:=ForAny(orbB,K->ForAny(orbA,H->ForAny(TT(K),b->not InSpan(b,H))));
   if arAB and arBA then stats.both:=stats.both+1; Print("BOTH ",[ORD,i],"\n");
   elif arAB then stats.arrowAB:=stats.arrowAB+1;
   elif arBA then stats.arrowBA:=stats.arrowBA+1;
   else stats.none:=stats.none+1; fi;
   # z and Z
   t:=First(AsList(n),x->not x^2 in d);
   u:=First(AsList(U),x->not x in R); z:=Comm(u,t);
   w0:=First(AsList(W),x->not x in R);
   Z:=Group(List(GeneratorsOfGroup(m),x->Comm(w0,x)));
   if z in Z then stats.zInZ:=stats.zInZ+1; fi;
   # P-supplied transvections must lie in gam
   if not ForAll(GeneratorsOfGroup(m),x->List(pcW,y->Vec(W,y^x)) in gam) then stats.lemmaFail:=stats.lemmaFail+1; fi;
   Print("case ",[ORD,i]," |T(B)|=",Length(TB)," |T(A)|=",Length(TA)," arrows AB/BA ",[arAB,arBA]," |orbA|,|orbB| ",[Length(orbA),Length(orbB)]," zInZ ",z in Z," dimW ",Length(pcW),"\n");
  od; od;
 od;
 Print(ORD," rd-profile ",Collected(stats.rd),"\n"); Unbind(stats.rd); Print(stats,"\n");
end;;
