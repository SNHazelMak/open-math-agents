SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Model8:=function()
 local n,H,F,T,X,u,v,i,j,k,l,diag,E,D,h,f,a,b,q,U,Z,W,ff,qq,pr,nr,br,root,tau,p,w,r,s,ex,lev,m,nb,bins,shots,co,ev,ab,ct,nh,nf,nt,pa,qa;
 # E = C4 x C2^3; its first two C2 coordinates are killed separately.
 E:=AbelianGroup(IsPcGroup,[4,2,2,2]); U:=SortedList(IndependentGeneratorsOfAbelianGroup(E),{a,b}->Order(a)>Order(b));
 h:=U[2]; f:=U[3]; H:=Group(h); F:=Group(f);
 W:=List(RightCosets(E,FrattiniSubgroup(E)),Representative);
 Z:=One(E); co:=0; shots:=0; ev:=0; ab:=0;
 # Compute normalized root counts from the actual coset power relations.
 root:=function(K,g,k) return Number(Elements(E),a->a^k*g in K)/Size(K); end;
 for tau in W do
   if tau in ClosureGroup(F,FrattiniSubgroup(E)) then continue; fi;
   for p in W do for q in W do
     co:=co+1; nh:=[]; nf:=[]; nt:=[]; lev:=0;
     for k in [2,4,8,16] do
       r:=List([Z,p,q,p*q],b->root(H,b^(k/2),k)); Add(nh,Sum(r));
       s:=List(Filtered([0..3],i->(i*k) mod 4=0),i->root(F,tau^(i*k/4),k)); Add(nf,Sum(s));
       if lev=0 and Sum(s)>s[1] then
         lev:=k; Assert(0,k>=4 and Sum(s)=2*s[1]);
         ex:=[];
         for b in [p,q,p*q*h] do
           Add(ex,Sum([0..3],i->root(F,tau^(i*k/4)*b^(k/2),k)));
         od;
         Assert(0,ex=2*r{[2,3,4]}); Add(nt,ex); shots:=shots+1;
       fi;
     od;
     if nh=nf then
       ab:=ab+1; Assert(0,Number(nt[1],u->u<>0)=1);
       if Index(ClosureGroup(FrattiniSubgroup(E),[h,p,q]),FrattiniSubgroup(E))=8 then ev:=ev+1; fi;
     fi;
   od; od;
 od;
 Print("primitive data / first threshold / matching abelian profiles / also independent in E: ",[co,shots,ab,ev],"\n");
end;;
Linear8:=function()
 local V,L,reps,w,A,B,z,a,b,c,d,mat,tests,ok,h,f,T,H,F,R,t,u,j,k,diag,i,e,S,g,dim,fixed,active;
 V:=Tuples([0,1]*Z(2),2); L:=Filtered(V,x->not IsZero(x)); tests:=0; ok:=0;
 for a in L do for b in L do
   if b=a then continue; fi;
   for c in V do
     tests:=tests+1;
     if ForAll(L,l->RankMat([[a*l,c*l],[c*l,b*l]])<=1) then ok:=ok+1; fi;
   od;
 od; od;
 Assert(0,tests=24 and ok=0); Print("scalar cross-block choices / survivors: ",[tests,ok],"\n");
 for dim in [0..2] do
   R:=AbelianGroup(IsPcGroup,Concatenation([4,4],List([1..2-dim],j->2)));
   g:=SortedList(IndependentGeneratorsOfAbelianGroup(R),{a,b}->Order(a)>Order(b));
   H:=Group(g[1],g[2]); f:=[g[1],g[2]];
   for j in [1..2-dim] do f[j]:=f[j]*g[2+j]; od;
   F:=Group(f); T:=FrattiniSubgroup(H); S:=Omega(R,2,1);
   Assert(0,Size(Intersection(H,F))=4*2^dim and FrattiniSubgroup(F)=T and ClosureGroup(H,F)=R);
   Assert(0,Index(S,T)=2^(2-dim));
   if dim=0 then
     for h in Elements(H) do for f in Elements(F) do
       Assert(0,((h*f)^2=One(R))=(h^2=f^2));
       if h*f in S then Assert(0,(h*f in T)=(h^2=One(R))); fi;
     od; od;
   fi;
   Print("diagonal overlap / image size: ",[dim,Index(S,T)],"\n");
 od;
 active:=0;
 for a in V do for b in V do
   if IsZero(a) and IsZero(b) then continue; fi;
   z:=Zero(a); mat:=[Concatenation(a,b),Concatenation(z,a),Concatenation(b,z)];
   if a<>b and not IsZero(a) and not IsZero(b) then Assert(0,RankMat(mat)=3);
   else Assert(0,RankMat(mat)=2); fi;
   active:=active+1;
 od; od;
 Print("active linear profiles: ",active,"\n");
end;;
Model8();
Linear8();
Print("models complete\n");
QUIT;
