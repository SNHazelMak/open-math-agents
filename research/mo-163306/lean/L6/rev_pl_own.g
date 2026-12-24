ctl:=function(o1,o2,o3)
 local B,gens,b,e1,e2,U,S,A,cnt,bad,g,ok,h,k,i;
 B:=AbelianGroup([o1,o2,o3]);gens:=GeneratorsOfGroup(B);b:=gens[1];e1:=gens[2];e2:=gens[3];
 U:=Omega(B,2,1);S:=ClosureGroup(U,b^2);
 if Omega(S,2,1)<>U then return fail;fi;
 A:=AutomorphismGroup(B);cnt:=0;bad:=0;
 for g in AsList(A) do
  if not ForAll(GeneratorsOfGroup(U),u->u^g=u) then continue;fi;
  if not ForAll(gens,x->x^-1*x^g in S) then continue;fi;
  ok:=true;h:=g;
  while not IsOne(h) do
   if Index(B,Subgroup(B,Filtered(AsList(B),x->x^h=x)))<4 then ok:=false;fi;
   h:=h^2;
  od;
  if ok then cnt:=cnt+1; if not IsOne(g^2) then bad:=bad+1;fi;fi;
 od;
 return [cnt,bad];
end;;
Print(ctl(16,4,2),ctl(32,4,2),ctl(16,4,4),ctl(16,2,2),"\n");
QUIT;
