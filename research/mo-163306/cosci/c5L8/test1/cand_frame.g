# Countercontrol to R1, not a proposed witness. T and X act by J_3(1);
# Y acts by J_2(1). N omits Y and restricts X to its square.
FrameControl:=function()
 local f,a,c,i,p,g,m,n,d;
 # 1=t,2=x,3=y,4=t^2,5=x^2,6..8=A,9..11=C,12..13=B.
 f:=FreeGroup(13); a:=GeneratorsOfGroup(f); c:=SingleCollector(a,2);
 SetPower(c,1,a[4]); SetPower(c,2,a[5]);
 for i in [0,1] do
  SetConjugate(c,6+3*i,1+i,a[6+3*i]*a[7+3*i]);
  SetConjugate(c,7+3*i,1+i,a[7+3*i]*a[8+3*i]);
  SetConjugate(c,6+3*i,4+i,a[6+3*i]*a[8+3*i]);
 od;
 SetConjugate(c,12,3,a[12]*a[13]);
 p:=GroupByRws(c);g:=Pcgs(p);
 d:=Subgroup(p,g{[5..13]});
 m:=Subgroup(p,g{Concatenation([2,3],[5..13])});
 n:=Subgroup(p,g{Concatenation([1,4],[5..13])});
 return [p,m,n,d];
end;;
Candidate:=function() return FrameControl()[1]; end;;
