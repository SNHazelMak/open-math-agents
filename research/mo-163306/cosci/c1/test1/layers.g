Read("cosci/c1/test1/bases.g");;
Read("cosci/c1/test1/coho.g");;
Read("cosci/c1/test1/parents.dat");;
H4R:=function(G)
 local d;
 d:=DerivedSubgroup(G);
 return ClosureGroup(FrattiniSubgroup(d),CommutatorSubgroup(d,G));
end;;
H4Layer:=function(e,U)
 local Y,T,l;
 Y:=PreImage(e.onto,U); T:=DerivedSubgroup(Y);
 l:=List([T,H4R(Y),FrattiniSubgroup(T),CommutatorSubgroup(T,Y),DerivedSubgroup(FrattiniSubgroup(Y)),Agemo(Y,2,2)],W->[Size(Image(e.onto,W)),H4Coord(e,Intersection(e.A,W))]);
 return l;
end;;
H4LayerCheck:=function(dt)
 local Q,L,e,S,M,N,tup,lab,rows,Hs,gs,a,b,c,ms,ns;
 Q:=SmallGroup(dt[1][1],dt[1][2]); L:=EvTriples(Q); e:=H4Univ(Q);
 S:=EvKernelsToC4(Q); rows:=[]; Hs:=[];ms:=[];ns:=[];
 for tup in dt do
  a:=tup[3];b:=PositionProperty(L[2],j->j[2]=tup[4]);
  if not IsBound(ns[b]) then ns[b]:=H4Layer(e,L[2][b][1]);fi;
  if ns[b][1][2]=[] then continue;fi;
  if not IsBound(ms[a]) then ms[a]:=H4Layer(e,S[a]);fi;
  for c in tup[4] do if not IsBound(Hs[c]) then Hs[c]:=H4Layer(e,L[1][c]);fi;od;
  gs:=Concatenation([ms[a],ns[b]],Hs{tup[4]});
  lab:=List(gs,l->List(l{[1..4]},x->x[1]*100+Length(x[2])));
  Add(rows,lab);
 od;
 if Length(rows)>0 then Print("ID ",dt[1][2]," ",Collected(rows),"\n");fi;
end;;
if not IsBound(OnlyLayer) then
for id4 in Set(parents4,x->x[2]) do
 H4LayerCheck(Filtered(parents4,x->x[2]=id4));
od;
fi;
