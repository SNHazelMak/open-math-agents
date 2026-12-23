Read("cosci/c4/test3/graded.g");;
Stats3:=List([1..11],i->0);;
MaxE3:=function(X)
 local recur,L,a,ct,S;
 S:=Soc2(X);a:=0;ct:=0;
 recur:=function(A,left)
  local x,B;
  if IsEmpty(left) then
   if Size(A)>a then L:=A;a:=Size(A);ct:=1;
   elif Size(A)=a then L:=Intersection(L,A);ct:=ct+1;fi;
   return;
  fi;
  while not IsEmpty(left) do
   x:=left[1];B:=ClosureGroup(A,x);
   left:=Filtered(left,y->not y in B);
   recur(B,Filtered(left,y->IsOne(Comm(x,y))));
  od;
 end;
 recur(S,Filtered(AsList(RightTransversal(X,S)),x->IsOne(x^2) and not x in S));
 return [a,L];
end;;
Extra3:=function(P,M,N,G,D,I,Y,Z,w,z,y)
 local E,LM,LN,L,R,C,JM,JN,CM,C0,T,El,i,h,off,ext,m,c,good,lv,KV,A,H;
 R:=Soc2(P);
 Stats3[1]:=Stats3[1]+1;
 if IsOne(Comm(z,w)) then return;fi;
 Stats3[2]:=Stats3[2]+1;
 E:=MaxE3(D);L:=E[2];LM:=MaxE3(M);LN:=MaxE3(N);
 Assert(0,LM=[2*E[1],ClosureGroup(L,z)] and LN=[2*E[1],ClosureGroup(L,w)]);
 Assert(0,IsSubset(L,I));
 if L<>I then Stats3[3]:=Stats3[3]+1;fi;
 C:=Centralizer(D,L);CM:=Centralizer(M,L);
 JM:=Centralizer(M,LM[2]);JN:=Centralizer(N,LN[2]);
 El:=List(G,MaxE3);off:=false;
 for i in [1..3] do
  A:=El[i];
  Assert(0,A[1]=2*E[1] and IsSubset(A[2],L) and IsSubset(LN[2],A[2]));
  if A[2]=L then
   Stats3[4]:=Stats3[4]+1;
   h:=First(AsList(G[i]),x->not x in N and IsOne(x^2) and x in Centralizer(G[i],L));
   Assert(0,h<>fail and CommutatorSubgroup(L,G[i])=CommutatorSubgroup(L,N));
   if i<>y then off:=true;Stats3[5]:=Stats3[5]+1;fi;
  fi;
 od;
 Assert(0,El[y][2]=L);
 if JN<>ClosureGroup(C,w) then return;fi;
 Stats3[6]:=Stats3[6]+1;
 T:=Centralizer(G[y],L);
 Assert(0,T=ClosureGroup(C,[w,z]));
 for H in [X->Term3(X,3),X->Agemo(X,2,2)] do
  if Comm(z,w) in R then
   Assert(0,H(T)=H(C) and H(JN)=H(C));
   for i in Difference([1,2,3],[y]) do
    Assert(0,IsSubset(H(Centralizer(G[i],L)),H(JM)));
   od;
  fi;
 od;
 if not off then return;fi;
 Stats3[7]:=Stats3[7]+1;
 Assert(0,Index(CM,C)=4 and Index(CM,JM)=2);
 Assert(0,Size(CommutatorSubgroup(Group(z),CM))=2 and IsSubset(R,CommutatorSubgroup(Group(z),CM)));
 Assert(0,Intersection(Soc2(M),D)=Soc2(D));
 if ForAll(El,a->a[2]=L) then Stats3[8]:=Stats3[8]+1;fi;
end;;
Print("Stats: escape, noncommuting pair, L>I, all L-lines, off L-lines, centralizer guard, off+guard, full L\n");
