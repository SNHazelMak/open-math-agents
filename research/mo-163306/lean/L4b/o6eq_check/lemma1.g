SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Chk := function(row, name)
  local p,m,n,d,ee,f,l,tight,cd,hm,hn,a,lm,ln,y,gs,q,img;
  p:=row[1]; m:=row[2]; n:=row[3]; d:=Intersection(m,n);
  ee:=Subgroup(p,Pcgs(p){[6..Length(Pcgs(p))]});
  f:=NaturalHomomorphismByNormalSubgroup(p,ee);
  l:=List(AllSubgroups(Image(f)),v->PreImage(f,v));
  tight:=Filtered(l,v->Index(ee,Centralizer(ee,v))=Index(v,ee));
  cd:=function(x) local h,z; h:=ee;
    for z in tight do if IsSubset(x,z) then h:=ClosureGroup(h,z); fi; od; return h; end;
  hm:=cd(m); hn:=cd(n); a:=cd(d);
  lm:=Intersection(hm,d); ln:=Intersection(hn,d); y:=ClosureGroup(lm,ln);
  q:=Index(hm,a); img:=Index(hn,ln);
  Print(name," q=",q," image=",img," [LM:A]=",Index(lm,a)," [LN:A]=",Index(ln,a),
    " Aab=",IsAbelian(a),"\n");
  Print("  [N,HM]<=LM: ",IsSubset(lm,CommutatorSubgroup(n,hm)),
        "  [M,HN]<=LN: ",IsSubset(ln,CommutatorSubgroup(m,hn)),"\n");
  Print("  M/LM=",IdGroup(m/lm)," D/LM=",IdGroup(d/lm)," N/LN=",IdGroup(n/ln)," D/LN=",IdGroup(d/ln),"\n");
  Print("  M/Y=",IdGroup(m/y)," N/Y=",IdGroup(n/y)," D/Y=",IdGroup(d/y),"\n");
  Print("  LM<=Phi(N): ",IsSubset(FrattiniSubgroup(n),lm)," LM<=N': ",IsSubset(DerivedSubgroup(n),lm),
        " LN<=Phi(N): ",IsSubset(FrattiniSubgroup(n),ln)," LM<=Phi(M): ",IsSubset(FrattiniSubgroup(m),lm),"\n");
  Print("  |HM'|=",Size(DerivedSubgroup(hm))," |HN'|=",Size(DerivedSubgroup(hn)),
        " HN/A=",IdGroup(hn/a)," HM/A=",IdGroup(hm/a)," d(M),d(N)=",[RankPGroup(m),RankPGroup(n)],"\n");
end;;
for i in [1..5] do
  Read(Concatenation("lean/L4b/yes_leaf_O6_plane_s1_eq/cand_",String(i),".g"));
  Chk(EvalString(Concatenation("cand_",String(i),"Mark()")), Concatenation("cand_",String(i)));
od;
QUIT;
