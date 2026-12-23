Read("../screenlib.g");
ScreenSelfTest();
SizeScreen([500,100]);;
LtcPower:=n->2^LogInt(n,2)=n;;
LtcStep:=function(P,A,inv)
  local iso,B,parts,M,labels,j,v,imgs,f,acts,mu,Y;
  iso:=IsomorphismPcGroup(A); B:=Image(iso);
  parts:=List(inv,a->Omega(Centre(P),2,LogInt(a,2)));
  M:=DirectProduct(parts);
  if Size(B)=1 then return M; fi;
  labels:=[];
  for j in [1..Length(parts)] do
    Append(labels,List(GeneratorsOfGroup(parts[j]),z->[j,z]));
  od;
  v:=List(labels,p->Image(Embedding(M,p[1]),p[2]));
  imgs:=a->List(labels,p->Image(Embedding(M,p[1]),Image(a,p[2])));
  f:=b->GroupHomomorphismByImages(M,M,v,imgs(PreImagesRepresentative(iso,b)));
  acts:=List(GeneratorsOfGroup(B),f);
  if fail in acts then Error("action"); fi;
  mu:=GroupHomomorphismByImages(B,Group(acts),GeneratorsOfGroup(B),acts);
  if mu=fail then Error("not an action"); fi;
  Y:=SemidirectProduct(B,mu,M);
  return Image(IsomorphismPcGroup(Y));
end;;
LtcWalk:=function(P,index,inv)
  local seed,A,Q,j,s,k;
  seed:=[Size(P),index,inv];
  if Size(P)=1 then Print("FIXED ",seed,"\n"); return; fi;
  for j in [1..6] do
    A:=AutomorphismGroup(P);
    s:=Size(A)*Product(inv,t->Size(Omega(Centre(P),2,LogInt(t,2))));
    if j=1 and (s>2*Size(P) or not LtcPower(s)) then return; fi;
    Print("EDGE ",seed," ",[j,Size(P),AbelianInvariants(Centre(P)),Size(A),s],"\n");
    if not LtcPower(s) then Print("EXIT ",seed,"\n"); return; fi;
    if s>2^15 then Print("CAP ",seed,"\n"); return; fi;
    Q:=LtcStep(P,A,inv);
    if Size(Q)<>s then Error("successor size"); fi;
    if Size(P)=s and IsomorphismGroups(P,Q)<>fail then Print("FIXED ",seed,"\n"); return; fi;
    P:=Q;
  od;
  Print("DEPTH ",seed,"\n");
end;;
LtcModId:=function()
  local i,g;
  for i in Concatenation([2015..3500],[1..2014],[3501..10000]) do
    g:=SmallGroup(512,i);
    if AbelianInvariants(g)=[2,128] and Size(Centre(g))=128 and
       Size(AutomorphismGroup(g))=512 and IsCyclic(Centre(g)) then return i; fi;
  od;
  Error("modular group not found");
end;;
mid:=LtcModId();;
Print("MODULAR ",mid,"\n");
if not IsCyclic(SmallGroup(512,1)) then Error("cyclic id"); fi;
for pair in [[1,1],[2,1],[4,1],[8,1],[16,1],[32,1],[64,1],[128,1],[256,1],[512,1],
             [8,3],[16,8],[16,6],[32,11],[32,17],[64,31],[64,51],[128,133],[128,160],
             [256,502],[256,538],[512,2014],[512,mid]] do
  for tw in [[2],[4],[2,2]] do
    LtcWalk(SmallGroup(pair[1],pair[2]),pair[2],tw);
  od;
od;
Print("ITER COMPLETE\n");
QUIT;
