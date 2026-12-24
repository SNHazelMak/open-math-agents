SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Reviewer check: (a) all maximal chains in the CD lattice give the same label multiset
# (label of cover A<B is [Index(B,A), CommutatorSubgroup(B,C_G(A))] as an actual subgroup);
# (b) the dual cover C(B)<C(A) has the same label.
rvCD:=function(G)
 local ys,wt,mm;
 ys:=Filtered(List(ConjugacyClassesSubgroups(G),Representative),y->IsSubgroup(y,Centre(G)));
 ys:=Concatenation(List(ys,y->AsList(ConjugacyClassSubgroups(G,y))));
 wt:=List(ys,y->Size(y)*Size(Centralizer(G,y))); mm:=Maximum(wt);
 return ys{Filtered([1..Length(ys)],i->wt[i]=mm)};
end;;
rvChains:=function(l,cov,i,top)
 local res,j,c;
 if i=top then return [[i]];fi;
 res:=[];
 for j in cov[i] do
   for c in rvChains(l,cov,j,top) do Add(res,Concatenation([i],c));od;
 od;
 return res;
end;;
rvCheck:=function(G,cnt)
 local l,n,cov,i,j,bot,top,ch,lab,ms,ref,c,k,cc,d,a,b;
 l:=rvCD(G); n:=Length(l);
 if n<3 or n>40 then return;fi;
 cc:=List(l,a->Centralizer(G,a));
 cov:=List([1..n],i->Filtered([1..n],j->j<>i and IsSubgroup(l[j],l[i]) and
     not ForAny([1..n],k->k<>i and k<>j and IsSubgroup(l[k],l[i]) and IsSubgroup(l[j],l[k]))));
 bot:=First([1..n],i->ForAll(l,y->IsSubgroup(y,l[i])));
 top:=First([1..n],i->ForAll(l,y->IsSubgroup(l[i],y)));
 lab:=function(i,j) return [Index(l[j],l[i]),CommutatorSubgroup(l[j],cc[i])];end;
 # dual check
 for i in [1..n] do for j in cov[i] do
   a:=Position(l,cc[j]); b:=Position(l,cc[i]);
   if not (j in cov[i] and b in cov[a]) or lab(a,b)<>lab(i,j) then cnt[3]:=cnt[3]+1;fi;
   cnt[4]:=cnt[4]+1;
 od;od;
 ch:=rvChains(l,cov,bot,top);
 if Length(ch)>200 then ch:=ch{[1..200]};fi;
 ref:=fail;
 for c in ch do
   ms:=List([1..Length(c)-1],k->lab(c[k],c[k+1]));
   ms:=List(ms,x->[x[1],SortedList(AsList(x[2]))]); Sort(ms);
   if ref=fail then ref:=ms; elif ms<>ref then cnt[2]:=cnt[2]+1;fi;
   cnt[1]:=cnt[1]+1;
 od;
end;;
rvcnt:=[0,0,0,0];;
for rvn in [8,16,32,64] do
 for rvi in [1..NrSmallGroups(rvn)] do
   rvg:=SmallGroup(rvn,rvi); if IsAbelian(rvg) then continue;fi;
   rvCheck(rvg,rvcnt);
 od;
 Print("through ",rvn,": chains ",rvcnt[1]," chainMismatch ",rvcnt[2]," dualFail ",rvcnt[3]," covers ",rvcnt[4],"\n");
od;
QUIT;
