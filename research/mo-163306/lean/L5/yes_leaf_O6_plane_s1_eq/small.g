# Check the cyclic B/S step using every abelian group of order 64.
SizeScreen([4000,24]);;
o6small:=function(b)
  local s,v,a,om,sections,moving;
  if not IsAbelian(b) then return [0,0]; fi;
  om:=Omega(b,2,1);
  if Size(om)<16 then return [0,0]; fi;
  sections:=0; moving:=0;
  for s in AllSubgroups(om) do
    if Size(s)<>16 or not IsCyclic(b/s) then continue; fi;
    sections:=sections+1;
    a:=First(b,g->not g^2 in s);
    for v in b do
      if Order(v)<>4 or v in s or not v^2 in s then continue; fi;
      moving:=moving+1;
      Assert(0,v^2=a^4 and Order(a)=8 and Size(Agemo(b,2,1))=4
        and IsCyclic(Agemo(b,2,1)) and Agemo(b,2,2)=Group(v^2));
      Assert(0,ForAll(b,g->g in s or not g^2 in s or g^2=v^2));
    od;
  od;
  return [sections,moving];
end;;
Print("cyclic sections, possible inverted elements: ",
  Sum([1..NrSmallGroups(64)],i->o6small(SmallGroup(64,i))),"\n");
QUIT;
