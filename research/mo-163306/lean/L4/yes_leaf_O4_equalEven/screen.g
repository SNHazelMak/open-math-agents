SizeScreen([4000,24]);;
Read("lean/L4/yes_leaf_O4_equalEven/extension.g");;
EEProbe:=function(kind)
 local f,j,s,ext,m,index,c,g,top,rows,opts,counts,pairs,phi;
 f:=EEFamily(kind);
 Print("kind ",kind," h=",Length(f.bs),"\n");
 opts:=[];
 for j in [1..Length(f.bs)] do
  ext:=EEBuild(f,[j]); g:=Pcgs(ext);
  phi:=FrattiniSubgroup(ext);
  top:=List(GeneratorsOfGroup(Intersection(phi,ModuleOfExtension(ext))),
      x->ExponentsOfPcElement(g,x){[11..14]});
  Print(j,": ",Filtered(top,x->not IsZero(x)),"\n");
 od;
 counts:=[];
 for j in [1..32] do
  s:=Filtered([1..Length(f.bs)],i->Random([0,1])=1);
  ext:=EEBuild(f,s);m:=EEMark(ext,kind);
  c:=List(m,x->Length(AbelianInvariants(x)));
  Add(counts,c);
  if c[1]<=5 and Length(opts)<4 then
   Add(opts,s); Print(s," ", List(m,AbelianInvariants)," ",List(m,x->Size(DerivedSubgroup(x))),"\n");
  fi;
 od;
 Print("ranks ",Collected(counts),"\n");
end;;
for k in [3,5] do EEProbe(k);od;
QUIT;
