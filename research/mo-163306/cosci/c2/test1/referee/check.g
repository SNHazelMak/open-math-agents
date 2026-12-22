SizeScreen([4000,24]);;
Skip1:=true;;
Read("cosci/c2/test1/rootlib.g");;
Read("cosci/c2/gen1/check.g");;
startRef:=Runtime();;
Need:=function(b) if not b then Error("referee check failed"); fi; end;;
FromClasses:=function(X)
 local c,p,s,j,one,r,children,record,tree;
 c:=ConjugacyClasses(X);
 p:=List(c,x->PositionProperty(c,y->Representative(x)^2 in y));
 s:=List(c,Size); one:=PositionProperty(c,x->IsOne(Representative(x)));
 children:=List(c,x->[]);
 for j in [1..Length(c)] do
  if j<>one then Append(children[p[j]],ListWithIdenticalEntries(s[j]/s[p[j]],j));fi;
 od;
 r:=List(children,Length);
 tree:=function(k) return [s[k],SortedList(List(children[k],tree))];end;
 record:=function(k)
  return [[Order(Representative(c[k])),s[k],r[k],Collected(List(children[k],h->[s[h],r[h]]))],s[k]];
 end;
 Need(tree(one)=RtTree(X));
 Need(Collected(Concatenation(List(Filtered([1..Length(c)],i->i<>one and r[i]>0),
    i->CallFuncList(ListWithIdenticalEntries,Reversed(record(i))))))=RtSig(X));
end;;
CheckMark:=function(P,M,N,G)
 local D,K,C,m,E,R,i,X,z,h,mc,rho,lines,b,qn,sg;
 D:=Intersection(M,N);
 K:=ClosureGroup(M,FrattiniSubgroup(P));
 C:=Intersection(N,K);
 E:=AsSSortedList(P);
 R:=List(E,x->[]);
 for z in E do Add(R[PositionSorted(E,z^2)],z);od;
 for X in G do
  Need(Size(X)=2*Size(N) and ForAll(Difference(AsList(X),AsList(N)),x->x^2 in C and IsEmpty(R[PositionSorted(E,x)])));
 od;
 lines:=List(G,X->Intersection(X,M));
 for z in N do
  h:=R[PositionSorted(E,z)]; mc:=X->Number(h,x->x in X);
  Need(Sum(G,mc)=Length(h)+2*mc(N));
  if not z in K then Need(IsEmpty(h));
  elif not z in D then
   Need(mc(M)=0 and mc(K)=0);
   for i in [1..3] do
    Need(mc(G[i])=mc(N)+Number(h,x->not x in K and not x in N and x in G[i]));
   od;
  else
   Need(mc(K)=Length(h) and mc(M)=mc(D)+Sum(lines,Y->mc(Y)-mc(D)));
   for i in [1..3] do
    Need(mc(G[i])=mc(N)+mc(lines[i])-mc(D)+Number(h,x->not x in M and not x in N and x in G[i]));
   od;
  fi;
 od;
 sg:=X->Sum(RtSig(X),a->a[1][3]*a[2]);
 qn:=sg(N);Need(ForAll(G,X->sg(X)>qn));
end;;
gs:=[];;
for m in [A1,A2,B1] do
 gs:=OurG(m);; CheckMark(m[1],m[2],m[3],gs);
 Need(not IsAbelian(m[3]) and Centralizer(m[1],m[3])=Centre(m[3]) and Faithful(m[3],gs) and Length(Set(gs,AbelianInvariants))=1);
 Print("Control ",Size(m[1])," |Z|=",List(gs,x->Size(Centre(x)))," G1/G3 differ at ",Filtered([1..14],i->EvInv(gs[1])[i]<>EvInv(gs[3])[i])," G RtSig types=",Length(Set(gs,RtSig))," kernel equality=",RtSig(m[2])=RtSig(m[3]),"\n");
od;
Print("Visited 3 controls. A2,B abelian quotients: ",List([A2,B1],m->AbelianInvariants(m[1])),"\n");
for n in [16,32,64] do
 ct:=0;; nt:=0;; eq:=0;; cyc:=0;;
 for j in [1..NrSmallGroups(n)] do
  if Runtime()-startRef>135000 then Print("CPU cap\n");break;fi;
  Ptest:=SmallGroup(n,j);ct:=ct+1; FromClasses(Ptest);
  if Length(AbelianInvariants(Ptest))<3 or not ForAny(AbelianInvariants(Ptest),x->x mod 4=0) then continue;fi;
  t:=EvTriples(Ptest);ms:=EvKernelsToC4(Ptest);
  for r in t[2] do
   N:=r[1];gs:=t[1]{r[2]};
   for M in ms do
    if Size(ClosureGroup(M,N))<>n then continue;fi;
    CheckMark(Ptest,M,N,gs);nt:=nt+1;
    if not IsAbelian(N) and Centralizer(Ptest,N)=Centre(N) and Length(Set(gs,AbelianInvariants))=1 and RtSig(M)=RtSig(N) and Length(Set(gs,RtSig))=1 then eq:=eq+1;fi;
   od;
  od;
 od;
 Print("R1/R2/R3/C1 order ",n," visited ",ct," groups, ",nt," markings, simultaneous eligible hits ",eq,", ms ",Runtime()-startRef,"\n");
od;
