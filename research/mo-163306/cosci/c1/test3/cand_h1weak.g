# Class-two exponent-four test of the profile-only strengthening.
# Marking returned in H1Data; p,q,r,s are central.
H1Data:=function()
  local F,x,y,u,a,b,c,p,q,r,s,gs,rels,i,j,comm,h,P,M,N,G;
  F:=FreeGroup(10); gs:=GeneratorsOfGroup(F);
  x:=gs[1]; y:=gs[2]; u:=gs[3]; a:=gs[4]; b:=gs[5]; c:=gs[6];
  p:=gs[7]; q:=gs[8]; r:=gs[9]; s:=gs[10];
  rels:=[x^2,y^2,u^2/q,a^2/s,b^2,c^2,p^2,q^2,r^2,s^2];
  comm:=List([1..10],i->List([1..10],j->One(F)));
  comm[1][2]:=p; comm[1][6]:=p; comm[2][6]:=p;
  comm[3][6]:=p*r; comm[3][4]:=p; comm[1][4]:=q;
  comm[1][5]:=r; comm[2][5]:=r;
  for i in [1..9] do for j in [i+1..10] do
    Add(rels,Comm(gs[i],gs[j])/comm[i][j]);
  od; od;
  h:=EpimorphismPGroup(F/rels,2,2);
  P:=Image(h); gs:=List(GeneratorsOfGroup(Source(h)),g->Image(h,g));
  M:=Subgroup(P,gs{[1,2,3,5,6,7,8,9]});
  N:=Subgroup(P,gs{[1,2,3,4,7,8,9,10]});
  G:=List([gs[5],gs[6],gs[5]*gs[6]],g->ClosureGroup(N,g));
  return rec(P:=P,M:=M,N:=N,G:=G);
end;;
Candidate:=function() return H1Data().P; end;;
