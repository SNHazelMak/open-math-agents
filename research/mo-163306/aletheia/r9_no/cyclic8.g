SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
start8:=Runtime();;
Check8:=function()
 local Y,g,z,D0,D1,D,G,a,j,U,V,s,q,dd,A,E,ct,id,pr,pi,cyc,m,stats,c;
 Y:=AbelianGroup(IsPcGroup,[8,2,2,2]); id:=IdGroup(Y);
 g:=ShallowCopy(IndependentGeneratorsOfAbelianGroup(Y)); SortBy(g,x->-Order(x)); z:=g[1];
 A:=FrattiniSubgroup(Y);
 D0:=Group(z^2,g[2],g[3]); D1:=Group(z,g[2]);
 E:=Filtered(Elements(Y),x->x^4=One(Y));
 G:=AutomorphismGroup(Y);
 Print("IDs visited 1: ",id," automorphism group ",Size(G),"\n");
 Assert(0,Size(A)=4 and Size(E)=32);
 cyc:=CyclicGroup(IsPcGroup,4); c:=MinimalGeneratingSet(cyc)[1]; stats:=[0,0];
 for m in Tuples([0,2],3) do
  pi:=GroupHomomorphismByImages(Y,cyc,g,Concatenation([c],List(m,j->c^j)));
  D:=Kernel(pi);
  if m=[0,0,0] then
   Assert(0,IsElementaryAbelian(D) and IsSubgroup(D,Omega(Y,2,1)));
   stats[1]:=stats[1]+1;
  else
   Assert(0,AbelianInvariants(D)=[2,2,4] and FrattiniSubgroup(D)=Intersection(A,D));
   Assert(0,not IsSubgroup(D,Omega(Y,2,1)));
   stats[2]:=stats[2]+1;
  fi;
 od;
 Print("C4 projections up to target inverse: elementary kernel / mixed ",stats,"\n");
 ct:=[0,0,0,0,0,0,0];
 for a in G do
  if Runtime()-start8>180000 then Error("CPU cap in cyclic tests"); fi;
  ct[1]:=ct[1]+1;
  if Order(a)>4 then continue; fi;
  ct[2]:=ct[2]+1;
  Assert(0,ForAll(g,x->x^-1*Image(a,x) in E));
  for j in [1,2] do
   if j=1 then D:=D1; else D:=D0; fi;
   dd:=GeneratorsOfGroup(D);
   if not ForAll(dd,x->Image(a,x) in D) then continue; fi;
   V:=Set(List(Elements(D),x->x^-1*Image(a,x)));
   ct[2+j]:=ct[2+j]+1;
   if j=1 then
    Assert(0,Size(V)<=4 and IsSubgroup(FrattiniSubgroup(D),A));
    if Size(V)=4 then ct[5]:=ct[5]+1; fi;
   else
    Assert(0,ForAll(V,x->x^2=One(Y)));
    Assert(0,ForAll(Elements(FrattiniSubgroup(D)),x->x^2=One(Y)));
    U:=List(Elements(D),x->x*Image(a,Image(a,x)));
    Assert(0,ForAll(U,x->x^2=One(Y)));
    for s in Filtered(Elements(A),x->Order(x)=4) do
     if Image(a,s)<>s then continue; fi;
     ct[6]:=ct[6]+1;
     q:=Set(Filtered(Elements(Y),x->x*Image(a,Image(a,x))=s),x->RightCoset(D,x));
     if Size(q)>0 then ct[7]:=ct[7]+1; fi;
     Assert(0,Size(q)<=2 and not RightCoset(D,One(Y)) in q);
    od;
   fi;
  od;
 od;
 Print("all / order <=4 / stable primitive / stable imprimitive / image four / fixed norms / attained ",ct,"\n");
end;;
Check8();
Print("CPU ms ",Runtime()-start8," cyclic eight complete\n");
QUIT_GAP(0);
