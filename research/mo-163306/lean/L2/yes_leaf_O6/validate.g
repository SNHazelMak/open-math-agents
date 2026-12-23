# Inclusion of all repeated indices covers power-conjugate and power-power
# overlaps for the relative-order-two collectors used here.
O6Validate:=function(data)
  local p,gs,i,j,k;
  p:=data[1];
  gs:=Pcgs(p);
  for i in gs do
    for j in gs do
      for k in gs do
        Assert(0,(i*j)*k=i*(j*k));
      od;
    od;
  od;
  Print("generator triples OK; order ",Size(p),"\n");
end;
