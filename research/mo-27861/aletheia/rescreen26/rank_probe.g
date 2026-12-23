G := SmallGroup(8,3);;
e := Elements(G);;
vs := Filtered(e, x -> Order(x)=2);;
Print("e=",Length(e)," vs=",Length(vs),"\n");
for i in [1..Length(vs)] do
  Print(i, " adj ", Filtered([1..Length(vs)],
    j -> Comm(vs[i],vs[j])=One(G)), "\n");
od;
Print("range ", [Length(vs),Length(vs)-1..1], "\n");
QUIT;
