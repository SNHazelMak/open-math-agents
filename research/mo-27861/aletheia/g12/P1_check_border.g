# Tight class-five layer sizes with p=5, plus the order-32 auxiliary test.
SizeScreen([220,100]);;
Print("GAP ",GAPInfo.Version,"\n");
P1Border:=function()
  local col,i,pc,iso,g,gs,x,y,w,a,b,z,j,f,B,s,u,h,v,pts,t,q,k,l,m,hom,images,num,tests,zero;
  # x,y,w=[y,x],a=[w,x],b=[w,y], three weight-four and two weight-five generators.
  col:=FromTheLeftCollector(10);
  for i in [1..10] do SetRelativeOrder(col,i,5); od;
  SetConjugate(col,2,1,[2,1,3,1]);
  SetConjugate(col,3,1,[3,1,4,1]); SetConjugate(col,3,2,[3,1,5,1]);
  SetConjugate(col,4,1,[4,1,6,1]); SetConjugate(col,4,2,[4,1,7,1]);
  SetConjugate(col,5,1,[5,1,7,1]); SetConjugate(col,5,2,[5,1,8,1]);
  SetConjugate(col,6,1,[6,1,9,1]); SetConjugate(col,6,2,[6,1,10,1]);
  SetConjugate(col,7,1,[7,1,10,1]); SetConjugate(col,8,2,[8,1,9,1]);
  UpdatePolycyclicCollector(col);
  if not IsConfluent(col) then Error("collector"); fi;
  pc:=PcpGroupByCollector(col);
  iso:=IsomorphismPcGroup(pc);
  g:=Image(iso); gs:=List(GeneratorsOfGroup(pc),e->Image(iso,e));
  x:=gs[2]; y:=gs[1]; w:=Comm(x,y); a:=Comm(w,x); b:=Comm(w,y);
  if [w,a,b]<>[gs[3],gs[5],gs[4]] then Error("collector order"); fi;
  z:=Centre(g); B:=Reversed(UpperCentralSeries(g))[3]; j:=Reversed(UpperCentralSeries(g))[4]; f:=FrattiniSubgroup(g);
  s:=g/B; u:=FrattiniSubgroup(s);
  h:=LogInt(Index(u,ClosureGroup(FrattiniSubgroup(u),CommutatorSubgroup(s,u))),5);
  v:=LogInt(Index(Intersection(j,f),B),5);
  tests:=[Size(g),NilpotencyClassOfGroup(g),LogInt(Index(g,f),5),LogInt(Size(z),5),LogInt(Index(B,z),5),h,v];
  Print("class-five borderline [n,c,d,r,u,h,v]=",tests,"\n");
  if tests<>[5^10,5,2,2,3,1,2] or Exponent(z)<>5 or not IsAbelian(j) then Error("borderline"); fi;
  zero:=One(g);
  pts:=Concatenation([zero],gs{[4..10]},[Product(gs{[4..10]})]);
  num:=0;
  for t in pts do
    for q in pts do
      k:=Comm(x,q)*Comm(w,q)*Comm(w,t)*Comm(t,y);
      l:=Comm(w,t)*Comm(k,x); m:=Comm(w,q)*Comm(k,y);
      if not (k in B and l in z and m in z) then Error("shift depth"); fi;
      if Comm(x*t,y*q)<>w*k or Comm(w*k,x*t)<>a*l or Comm(w*k,y*q)<>b*m then Error("shift formulas"); fi;
      images:=Concatenation([y*q,x*t,w*k,b*m,a*l],gs{[6..10]});
      hom:=GroupHomomorphismByImages(g,g,gs,images);
      if hom=fail or not IsBijective(hom) then Error("shift lift"); fi;
      num:=num+1;
    od;
  od;
  Print("verified ",num," shift pairs (including all 14 elementary directions)\n");
end;;
P1Two:=function()
  local i,g,f,z,h,found;
  found:=[];
  for i in [1..NrSmallGroups(32)] do
    g:=SmallGroup(32,i); z:=Centre(g); f:=FrattiniSubgroup(g);
    if Size(z)=4 and Exponent(z)=2 and Size(f)=8 and IsSubgroup(f,z) and not IsAbelian(g/z) then
      h:=LogInt(Index(f,ClosureGroup(FrattiniSubgroup(f),CommutatorSubgroup(f,g))),2);
      if h<2 then Error("order-32 contradiction"); fi;
      Add(found,[i,h]);
    fi;
  od;
  Print("order 32 matching auxiliary shape [index,h]=",found,"\n");
end;;
P1Two();
P1Border();
Print("DONE\n");
QUIT;
