Lop2library:=true;;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g21/Lop2_check2.g");
# Exact elementary rank until target reached. Maximal elementary subgroups
# larger than the central socle lie in a centralizer of a noncentral p-element.
Lop2rank:=function(P,p,target)
 local z,best,H,C,x;
 z:=Centre(P); best:=LogInt(Size(Omega(z,p,1)),p);
 if best>=target or z=P then return best; fi;
 H:=Omega(P,p,1);
 if IsAbelian(H) then return LogInt(Size(H),p); fi;
 for C in ConjugacyClasses(P) do
  x:=Representative(C);
  if Order(x)=p and not x in z then
   best:=Maximum(best,Lop2rank(Centralizer(P,x),p,target));
   if best>=target then return best; fi;
  fi;
 od;
 return best;
end;
Lop2shifts:=function(P,p)
 local gs,ss,ims,g,s,i,T,a;
 gs:=MinimalGeneratingSet(P); ss:=Pcgs(Omega(Centre(P),p,1)); T:=[];
 for i in [1..Length(gs)] do
  for s in ss do
   ims:=ShallowCopy(gs); ims[i]:=gs[i]*s;
   a:=GroupHomomorphismByImages(P,P,gs,ims);
   if a=fail or not IsBijective(a) then Error("central shift"); fi;
   Add(T,a);
  od;
 od;
 g:=Group(T);
 if not IsElementaryAbelian(g) or Size(g)<>p^Length(T) then Error("shift rank"); fi;
 return Length(T);
end;
Lop2direct:=function(n,ids,onlyties)
 local i,P,R,A,T,m,b,e,ct,ok;
 ct:=0; ok:=0;
 for i in ids do
  P:=SmallGroup(n,i);
  if IsAbelian(P) then continue; fi;
  R:=Lop2module(P,3);
  if R=fail or (onlyties and R[2]<>R[4]) then continue; fi;
  ct:=ct+1;
  A:=AutomorphismGroup(P);
  if not IsPGroup(A) or Size(A) mod 3<>0 then continue; fi;
  T:=Image(IsomorphismPcGroup(A)); m:=Lop2rank(P,3,100);
  b:=m;
  if R[5]<3 then b:=Maximum(b+1,R[1]*R[2]); fi;
  if R[5]=2 then e:=Lop2shifts(P,3); else e:=Lop2rank(T,3,b); fi;
  if e<b then Error("actual elementary rank"); fi;
  Print("DIRECT ",[n,i]," d,r,k,h,c=",R," source=",m," target>=",e,"\n");
  ok:=ok+1;
 od;
 Print("DIRECT TOTAL ",n," tiesOnly=",onlyties," inspected=",ct," pAut=",ok,"\n");
end;
Lop2direct(729,[1..504],true);
Lop2direct(2187,[1..500],true);
Lop2direct(729,[135,467],false);
Lop2direct(2187,[6516,6524,6567],false);
Print("COMPLETE\n");
QUIT_GAP(0);
