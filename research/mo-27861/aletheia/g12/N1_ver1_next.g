SizeScreen([220,100]);;
Read("N1_check_lib.g");
LiftOrder:=function(P,N)
  local a,s,pi,q;
  a:=AutomorphismGroup(P);
  s:=Stabilizer(a,N,function(n,x) return Image(x,n); end);
  pi:=NaturalHomomorphismByNormalSubgroup(P,N); q:=Image(pi);
  return Length(Orbit(s,GeneratorsOfGroup(q),function(t,x)
     return List(t,g->Image(pi,Image(x,PreImagesRepresentative(pi,g)))); end));
end;;
CheckNext:=function()
 local ids,i,P,A,Ns,orbit,N,step,l,m,stats,row;
 ids:=[60,62,71,72,95,96,202,203,204,205,207,251]; stats:=[];
 for i in ids do
   P:=SmallGroup(64,i); A:=AutomorphismGroup(P);
   Ns:=Filtered(NormalSubgroups(P),N->Size(N)=8 and IdGroup(P/N)=[8,3]);
   for orbit in Orbits(A,Ns,function(n,x) return Image(x,n); end) do
     N:=orbit[1]; m:=Length(orbit);
     if not N1NodeOK(P,N) or IsSubgroup(Centre(P),N) or
        not ForAny(Elements(Centre(P)),z->Order(z)=2 and not z in N) or LiftOrder(P,N)<>4 then continue; fi;
     step:=N1Step(P,N);
     if step.status<>"ok" then continue; fi;
     l:=LiftOrder(step.P,step.N);
     if not l in [4,8] then Error("lifting monotonicity"); fi;
     row:=[Size(step.P),l,IsSubgroup(Centre(step.P),step.N)];
     Print("P=[64,",i,"] multiplicity=",m," [successor size, lift order, central kernel]=",row,"\n");
     Append(stats,List([1..m],j->row));
   od;
 od;
 Print("total=",Length(stats)," successor stats=",Collected(stats),"\nDONE\n");
end;;
CheckNext();
QUIT;
