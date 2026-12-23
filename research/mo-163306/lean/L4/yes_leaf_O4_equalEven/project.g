SizeScreen([4000,24]);;
Read("lean/L4/yes_leaf_O4_equalEven/extension.g");;
EEProject:=function(kind)
 local f,j,s,ext,g,mask,rows,i;
 f:=EEFamily(kind);
 for j in [1..Length(f.bs)] do
  ext:=EEBuild(f,[j]); g:=Pcgs(ext);
  mask:=x->ExponentsOfPcElement(g,x){[7..14]}*[1,2,4,8,16,32,64,128];
  rows:=Concatenation(List([1..6],i->mask(g[i]^2)),
       Concatenation(List([1..6],i->List([1..i-1],k->mask(Comm(g[i],g[k]))))));
  Print(kind," ",j," ",rows,"\n");
 od;
end;;
for k in [1,2,3,4,5,6,7,8,9,10,19,20,21,22,35,36,37,38] do EEProject(k);od;
QUIT;
