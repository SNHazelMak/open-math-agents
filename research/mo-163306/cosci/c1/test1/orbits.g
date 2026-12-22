OnlyHalves:=true;;
Read("cosci/c1/test1/halves.g");;
Read("cosci/c1/test1/halves128.dat");;
H4Orbit:=function(data)
 local L,id,S,A,P,T,MS,t,pairs,i,orb,oo,j,keep,images,rr,act,key,QQ,x,ind,d,M,N,sel;
 keep:=[];
 for id in Set(data,y->y[2]) do
  L:=Filtered(data,y->y[2]=id); P:=SmallGroup(128,id);
  A:=AutomorphismGroup(P); MS:=EvKernelsToC4(P); T:=EvTriples(P);
  pairs:=List(L,y->[MS[y[3]],First(T[2],t->t[2]=y[4])[1]]);
  act:=function(x,g) return [Image(g,x[1]),Image(g,x[2])];end;
  sel:=[];ind:=0;
  for i in [1..Length(pairs)] do
   if i in sel then continue;fi;
   orb:=Orbit(A,pairs[i],act);
   oo:=List(orb,p->Position(pairs,p));Assert(0,not fail in oo);
   Append(sel,oo);Add(keep,L[i]);ind:=ind+1;
  od;
  Print(id," pairs ",Length(pairs)," orbits ",ind,"\n");
 od;
 return keep;
end;;
if not IsBound(OnlyOrbit) then
 keys4:=Filtered(Intersection(Set(Y4[1],x->x[1]),Set(Y4[2],x->x[1])),k->k[1]=4);;
 Print("R ",StructureDescription(SmallGroup(32,45)),"\n");
 small4:=List(Y4,L->H4Orbit(Filtered(L,y->y[1] in keys4)));;
 Print(List(small4,Length),"\n");
 PrintTo("cosci/c1/test1/orbits.dat","small4:=",small4,";;\n");
fi;
