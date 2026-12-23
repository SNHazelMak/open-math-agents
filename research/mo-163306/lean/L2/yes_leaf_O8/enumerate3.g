base:="/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L2/yes_leaf_O8/";;
Read("explore.g");;
Ls:=Filtered(AllSubgroups(ZT),L->Size(L)=8 and IsSubset(L,Image(sQ,L)));;
rows:=[];;
for i in [1..Length(Ls)] do
 h:=NaturalHomomorphismByNormalSubgroup(Q,Ls[i]); P:=Image(h);
 M:=Image(h,MQ); N:=Image(h,NQ);
 im:=EvInv(M); inn:=EvInv(N); Add(rows,[EvMatch(im,inn),i,P,M,N,AbelianInvariants(M),AbelianInvariants(N)]);
od;
Sort(rows,function(x,y) return x[1]>y[1] or (x[1]=y[1] and x[2]<y[2]);end);
Print("stable-rank3 ",Length(Ls),"\n");
for k in [1..Minimum(3,Length(rows))] do
 r:=rows[k]; Print("row ",k," match=",r[1]," l=",r[2]," Mab=",r[6]," Nab=",r[7],"\n");
 PrintTo(Concatenation(base,"cand_",String(k+9),".g"),
  "# central symmetric extension ",r[2],"; MN invariant match ",Float(r[1]),"\n",
  "Candidate:=function() return PcGroupCode(",CodePcGroup(r[3]),",",Size(r[3]),"); end;;\n");
od;
QUIT;
