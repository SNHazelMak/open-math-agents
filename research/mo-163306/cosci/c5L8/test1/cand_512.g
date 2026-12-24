# Fixed PC presentation extracted from a Y=SmallGroup(128,184) amalgam.
Control512:=function()
 local a,c,p,g,m,n;
 a:=GeneratorsOfGroup(FreeGroup(9));c:=SingleCollector(a,2);
 SetPower(c,1,a[5]*a[7]); SetPower(c,3,a[6]); SetPower(c,4,a[7]);
 SetPower(c,6,a[8]); SetPower(c,7,a[9]);
 SetConjugate(c,3,1,a[3]*a[8]); SetConjugate(c,3,2,a[3]*a[9]);
 SetConjugate(c,4,1,a[4]*a[6]*a[8]); SetConjugate(c,4,2,a[4]*a[8]*a[9]);
 SetConjugate(c,4,3,a[4]*a[9]); SetConjugate(c,5,1,a[5]*a[8]);
 SetConjugate(c,5,4,a[5]*a[8]); SetConjugate(c,7,1,a[7]*a[8]);
 p:=GroupByRws(c);g:=Pcgs(p);
 m:=Subgroup(p,[g[1],g[2],g[3],g[5]*g[7]]);
 n:=Subgroup(p,g{[3..9]});
 return [p,m,n];
end;;
Candidate:=function() return Control512()[1]; end;;
