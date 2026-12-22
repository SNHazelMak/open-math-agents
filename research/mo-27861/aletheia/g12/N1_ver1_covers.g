SizeScreen([220,100]);;
Read("N1_check_lib.g");
CheckN1Covers:=function()
 local i,P,Z,Ns,m,orbit,N,q,pi,Q,A,S,L,pre,npre,all,rows,detail,o,fate,
       split,actual,nondirect,tally,sizes,rep,list,norbits,nodes,scanned,passed;
 npre:=0; all:=0; rows:=[]; detail:=[]; sizes:=[]; norbits:=0; nodes:=0;
 scanned:=0; passed:=0;
 for i in [1..NrSmallGroups(64)] do
   P:=SmallGroup(64,i);
   if IsAbelian(P) then continue; fi;
   Z:=Centre(P);
   pre:=Size(Z)>=8 and Length(AbelianInvariants(Z))>=2;
   if pre then npre:=npre+1; fi;
   Ns:=Filtered(NormalSubgroups(P),N->Size(N)=8 and not IsSubgroup(N,DerivedSubgroup(P)));
   if IsEmpty(Ns) then continue; fi;
   scanned:=scanned+Length(Ns);
   if not pre then
     if ForAny(Ns,N->N1NodeOK(P,N)) then Error("unsafe prefilter"); fi;
     continue;
   fi;
   A:=AutomorphismGroup(P);
   all:=all+Length(Ns);
   for orbit in Orbits(A,Ns,function(N,a) return Image(a,N); end) do
     norbits:=norbits+1;
     N:=orbit[1]; m:=Length(orbit);
     pi:=NaturalHomomorphismByNormalSubgroup(P,N); Q:=Image(pi); q:=IdGroup(Q)[2];
     S:=Stabilizer(A,N,function(N,a) return Image(a,N); end);
     if Size(S)*m<>Size(A) then Error("orbit"); fi;
     L:=Length(Orbit(S,GeneratorsOfGroup(Q),function(t,a)
       return List(t,x->Image(pi,Image(a,PreImagesRepresentative(pi,x)))); end));
     if L<4 or Size(S) mod L<>0 then Error("lift"); fi;
     if N1NodeOK(P,N) then passed:=passed+m; fi;
     o:=N1Orbit(P,N,4096,6);
     if o.fate="big" then
       if Length(o.keys)<>3 or o.keys[2][1]<>8*Size(S)/L then Error("order"); fi;
       Append(sizes,List([1..m],x->[o.keys[2][1],o.keys[3][1]]));
     fi;
     split:=ForAny(Elements(Z),x->Order(x)=2 and not x in N);
     nondirect:=not IsSubgroup(Z,N);
     Append(rows,List([1..m],x->[i,q,L,o.fate,split,nondirect]));
   od;
 od;
 Print("groups passing prefilter=",npre," raw kernels=",scanned," filtered kernels=",all,
       " filtered orbits=",norbits," nodeOK=",passed,"\n");
 Print("fates=",Collected(List(rows,r->r[4])),"\n");
 Print("big sizes=",Collected(sizes),"\n");
 actual:=Filtered(rows,r->r[4]="big"); list:=Set(List(actual,r->r{[1,2]}));
 Print("big classes=",Length(list)," ",list,"\n");
 Print("all in big classes by Q,Lambda=",Collected(List(Filtered(rows,r->r{[1,2]} in list),r->r{[2,3]})),"\n");
 Print("actual big by Q,Lambda,central section,N not central=",Collected(List(actual,r->r{[2,3,5,6]})),"\n");
 Print("actual big surviving lift + central section + noncentral kernel=",Collected(List(Filtered(actual,r->r[3]=4 and r[5] and r[6]),r->r{[1,2]})),"\n");
 Print("DONE\n");
end;;
CheckN1Covers();
QUIT;
