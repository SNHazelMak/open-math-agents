SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckCyclicMax:=function()
  local n,Q,G,g,i,L,t,h,H,odd,cl,trans,exceptional,classes,check,
    I,r,x,y,v,B,U,w,z,tested,auto,T,F,sg,now;
  now:=Runtime(); classes:=0; trans:=0; exceptional:=0; tested:=0;
  for n in [2,4,8,16] do
    for i in [1..NumberSmallGroups(2*n)] do
      Q:=SmallGroup(2*n,i);
      if IsCyclic(Q) then continue; fi;
      for G in Filtered(MaximalSubgroups(Q),IsCyclic) do
        g:=First(Elements(G),x->Order(x)=n);
        for L in Filtered(MaximalSubgroups(Q),X->X<>G) do
          t:=First(Elements(L),x->not x in G);
          odd:=Filtered(Elements(Q),x->not x in G and not x in L);
          h:=odd[1];
          cl:=Set(Concatenation(List(Elements(Q),x->List([1,3..2*n-1],j->(h^x)^j))));
          classes:=classes+1;
          if cl=odd or Set(odd)=cl then trans:=trans+1;
          else
            exceptional:=exceptional+1;
            if n<4 or not ForAll(Filtered(Elements(L),x->not x in G),x->Order(x)=n)
              or (n=4 and not IsAbelian(Q)) then Error("orbit exception ",[n,i]); fi;
          fi;
        od;
      od;
    od;
    Print("Through |Q|=",2*n," tests=",classes," transitive=",trans," exceptional=",exceptional,"\n");
  od;
  # I=C4 x C4, t:x->x+y, y->y. Check h^2=1, (h-1)^2=0,
  # commuting with t, inverting y. The fixed vector v+y has order four.
  I:=AbelianGroup([4,4]); x:=GeneratorsOfGroup(I)[1]; y:=GeneratorsOfGroup(I)[2];
  t:=GroupHomomorphismByImages(I,I,[x,y],[x*y,y]);
  for h in Elements(AutomorphismGroup(I)) do
    if Image(h,y)<>y^-1 or not ForAll([x,y],r->Image(h,Image(h,r))=r and
      Image(h,Image(t,r))=Image(t,Image(h,r)) and Image(h,Image(h,r)/r)=Image(h,r)/r) then continue; fi;
    v:=Image(h,x)/x; w:=v*y;
    if Order(v)>2 or Order(w)<>4 or Image(h,Image(t,w))<>w then Error("terminal fixed point"); fi;
    tested:=tested+1;
  od;
  Print("Terminal controls ",tested,"\n");
end;;
CheckCyclicMax();
QUIT;
