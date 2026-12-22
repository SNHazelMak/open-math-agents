SetPrintFormattingStatus("*stdout*",false);
CheckArrow := function(g)
  local a,i,o,z;
  a := AutomorphismGroup(g);
  i := InnerAutomorphismsAutomorphismGroup(a);
  o := Index(a,i);
  z := Size(Centre(g));
  if not IsNormal(a,i) or Size(i)*z<>Size(g) or Size(a)*z<>Size(g)*o
     or ((Size(a)=Size(g))<>(o=z)) then
    Error("order or normality check failed for ",IdGroup(g));
  fi;
  return [a,z,o];
end;
CheckLibrary := function()
  local g,h,k,r,s;
  g := SmallGroup(640,21455);
  h := SmallGroup(640,21536);
  for k in [g,h] do
    r := CheckArrow(k);
    s := Image(IsomorphismPcGroup(r[1]));
    Print(IdGroup(k)," ab=",AbelianInvariants(k)," |Z|=",r[2]," |Out|=",r[3],
          " Aut=",IdGroup(s)," isG=",IsomorphismGroups(s,g)<>fail,
          " isH=",IsomorphismGroups(s,h)<>fail,"\n");
  od;
end;
CheckChoices := function()
  local n,a,p,i,bs,b,sg;
  n := ExtraspecialGroup(32,"-");
  a := AutomorphismGroup(n);
  p := IsomorphismPermGroup(a);
  i := Image(p,InnerAutomorphismsAutomorphismGroup(a));
  bs := Filtered(List(ConjugacyClassesSubgroups(Image(p)),Representative),
          b -> Size(b)=20 and IsTrivial(Intersection(i,b)) and AbelianInvariants(b)=[4]);
  Print("eligible B classes: ",Length(bs),"\n");
  for b in bs do
    sg := PreImage(p,b);
    Print("B=",IdGroup(sg)," product=",IdGroup(SemidirectProduct(sg,IdentityMapping(sg),n)),"\n");
  od;
end;
Scan := function(bound)
  local m,j,g,u,v,h,k,tot,pres,both,coll,fix,ret,other;
  tot:=0;pres:=0;both:=0;coll:=0;fix:=0;ret:=0;other:=0;
  for m in [1..bound] do
    for j in [1..NumberSmallGroups(m)] do
      g:=SmallGroup(m,j);
      u:=CheckArrow(g);
      tot:=tot+1;
      if Size(u[1])<>m then continue; fi;
      pres:=pres+1;
      h:=Image(IsomorphismPermGroup(u[1]));
      v:=CheckArrow(h);
      if Size(v[1])<>m then continue; fi;
      both:=both+1;
      k:=Image(IsomorphismPermGroup(v[1]));
      if IdGroup(h)=IdGroup(g) then
        if IdGroup(k)<>IdGroup(h) then Error("inconsistent fixed point"); fi;
        fix:=fix+1;
      elif IdGroup(k)=IdGroup(h) then
        coll:=coll+1;
        Print("collapse: ",IdGroup(g)," -> ",IdGroup(h)," -> ",IdGroup(k),"\n");
      elif IdGroup(g)=IdGroup(k) then
        ret:=ret+1;
      else
        other:=other+1;
      fi;
    od;
  od;
  Print("bound=",bound," total=",tot," preserve=",pres," both=",both,
        " fixed=",fix," collapse=",coll," return=",ret," other=",other,"\n");
end;
CheckChoices();
CheckLibrary();
Scan(64);
QUIT;
