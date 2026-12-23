# EE1: quotient generators t,v,x,y,t^2,l; module rows a,b,u,i,w,z,p,q.
EEFamily:=function(kind)
 local a,c,Q,f,T,V,L,x,y,A,h,bs,k;
 a:=GeneratorsOfGroup(FreeGroup(6));
 c:=SingleCollector(a,2);
 SetPower(c,1,a[5]);
 if kind=1 then SetConjugate(c,2,1,a[2]*a[6]);fi;
 Q:=GroupByRws(c);
 f:=function(masks)
  return IdentityMat(8,GF(2))+List(masks,n->List([0..7],i->QuoInt(n,2^i) mod 2)*Z(2));
 end;
 T:=f([0,0,1,4,0,8,0,64]);
 L:=f([0,0,0,0,0,0,1,4]);
 V:=f([0,0,0,0,0,0,4,6]);
 x:=f([0,0,0,0,1,2,0,0]);
 y:=f([0,0,0,0,2,3,0,0]);
 if kind=2 then
  T:=f([0,0,1,4,0,8,0,0]);
  L:=f([0,0,0,0,0,0,1,2]);
  V:=f([0,0,0,0,0,0,2,3]);
 fi;
 if kind>=3 then
  T:=f([0,0,1,2,0,QuoInt(kind-3,4) mod 4,4,8]);
  L:=f([0,0,0,0,0,0,2,3]);
  V:=f([0,0,0,1,0,(kind-3) mod 4,QuoInt(kind-3,16) mod 4,4+QuoInt(kind-3,64) mod 4]);
 fi;
 A:=GModuleByMats([T,V,x,y,T^2,L],GF(2));
 h:=TwoCohomology(Q,A);
 bs:=List(Basis(Range(h.cohom)),v->PreImagesRepresentative(h.cohom,v));
 return rec(Q:=Q,A:=A,bs:=bs,kind:=kind);
end;;
EEBuild:=function(f,s)
 local E;
 E:=Extension(f.Q,f.A,Sum(s,i->f.bs[i]));
 Assert(0,IsInternallyConsistent(Pcgs(E)));
 return E;
end;;
EEMark:=function(P,kind)
 local g;
 g:=Pcgs(P);
 if kind>=3 then
  return [P,Subgroup(P,g{Difference([1..14],[1,5])}),
    Subgroup(P,g{Difference([1..14],[3,4])})];
 fi;
 return [P,Subgroup(P,Concatenation([g[5]*g[2],g[3],g[4]],g{[6..14]})),
   Subgroup(P,g{Difference([1..14],[3,4])})];
end;;

# X has coordinates a,b,u,i,w,z,p,q. Its last three squares can be in <a,b>.
# Outside X the relative orders are 4,2,2,2,2 on t,v,x,y,l.
EETwist:=function(A,sq,r)
 local c,word,i,j,k,H,f,P,g,m,n;
 c:=FromTheLeftCollector(13);
 word:=v->Concatenation(List(Filtered([6..13],i->QuoInt(v,2^(13-i)) mod 2=1),i->[i,1]));
 for i in [1..13] do SetRelativeOrder(c,i,2);od;
 SetRelativeOrder(c,1,4);
 for i in [1..5] do
  if r[i]<>0 then SetPower(c,i,word(r[i]));fi;
  for j in [1..i-1] do
   k:=5+(i-1)*(i-2)/2+j;
   if r[k]<>0 then SetCommutator(c,i,j,word(r[k]));fi;
  od;
  for j in [1..8] do
   if A[i][j]<>0 then SetCommutator(c,14-j,i,word(A[i][j]));fi;
  od;
 od;
 for i in [1..3] do
  if sq[i]<>0 then SetPower(c,9-i,word(sq[i]));fi;
 od;
 UpdatePolycyclicCollector(c);
 Assert(0,IsConfluent(c));
 H:=PcpGroupByCollector(c);
 f:=IsomorphismPcGroup(H); P:=Image(f);
 g:=List(GeneratorsOfGroup(H),z->Image(f,z));
 Assert(0,Size(P)=16384 and IsInternallyConsistent(Pcgs(P)));
 m:=Subgroup(P,g{[2..13]});
 n:=Subgroup(P,g{Difference([1..13],[3,4])});
 return [P,m,n,g];
end;;
EEAction:=function(tz,vz,vp,vq,l)
 return [[0,0,1,2,0,tz,4,8],[0,0,0,1,0,vz,vp,4+vq],
  [0,0,0,0,1,2,0,0],[0,0,0,0,2,3,0,0],Concatenation([0,0,0,0,0,0],l)];
end;;
