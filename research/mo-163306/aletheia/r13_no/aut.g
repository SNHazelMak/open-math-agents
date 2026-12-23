SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
DerivedImages:=function(i)
  local h,a,s,b,z,sub,g,c,profiles,inn,n;
  h:=SmallGroup(16,i); a:=AutomorphismGroup(h); s:=SylowSubgroup(a,2);
  inn:=InnerAutomorphismsAutomorphismGroup(a); z:=Center(h);
  if Size(inn)<>4 or Size(DerivedSubgroup(h))<>2 or
    DerivedSubgroup(h)<>FrattiniSubgroup(h) then Error("type"); fi;
  profiles:=[]; n:=0;
  sub:=ConjugacyClassesSubgroups(s);
  for b in sub do
    g:=Representative(b);
    if DerivedSubgroup(g)<>inn then continue; fi;
    c:=Subgroup(h,List(Cartesian(Elements(h),Elements(g)),p->p[1]^-1*Image(p[2],p[1])));
    if not IsSubgroup(c,z) or Size(g)>32 then Error("image"); fi;
    Add(profiles,[Size(g),Size(c),c=z]); n:=n+Size(b);
  od;
  Print("id=",i," Sylow=",Size(s)," classes=",Length(sub),
        " acceptable subgroups=",n," class data=",profiles,"\n");
end;;
for id in [11,12,13] do DerivedImages(id); od;
Print("DONE derived actions\n");
QUIT;
