OnlyGlue:=true;;
Read("cosci/c1/test1/glue.g");;
Read("cosci/c1/test1/coho.g");;
Read("cosci/c1/test1/glue.dat");;
H4Apply:=function(L)
 local Q,M,N,e,m,n,stem,y,a,w,W,K,G,T,C,f,g,R,ph,sv,pk;
 Q:=L[1]; M:=L[2]; N:=L[3]; e:=H4Univ(Q);
 m:=H4Stem(e,M);n:=H4Stem(e,N);
 if m=[] or n=[] then return ["empty",Length(m),Length(n)];fi;
 stem:=[m,n];
 W:=List(L{[2..6]},Y->PreImage(e.onto,Y));
 sv:=function(B)
  local S;
  S:=H4Coord(e,Intersection(e.A,B));
  return [Size(Image(e.onto,B)),ForAny(stem,t->H4Dim(S)=H4Dim(Concatenation(S,t)))];
 end;
 ph:=Y->FrattiniSubgroup(DerivedSubgroup(Y));
 R:=Y->ClosureGroup(ph(Y),CommutatorSubgroup(DerivedSubgroup(Y),Y));
 for f in [ph,R,Y->DerivedSubgroup(FrattiniSubgroup(Y)),Y->Agemo(Y,2,2),Y->CommutatorSubgroup(DerivedSubgroup(Y),Y)] do
  a:=List(W,Y->sv(f(Y)));
  for K in [[1,2],[3..5]] do
   if ForAny(K,i->a[i][2] and a[i][1]>Minimum(List(K,j->a[j][1]))) then return ["unequal"];fi;
   if ForAll(K,i->a[i][1]=1) and ForAny(K,i->a[i][2]) and Length(Set(K,i->IdGroup(L[i+1])))>1 then return ["descent"];fi;
  od;
 od;
 return ["open",Length(m),Length(n),List([M,N],Y->AbelianInvariants(DerivedSubgroup(Y))),Size(DerivedSubgroup(L[4]))];
end;;
H4Batch:=function(lo,hi)
 local i,j,S,T,t0,row,L,k,rows,ans,reps;
 S:=[];T:=[];t0:=Runtime();rows:=[];reps:=[];
 for k in [lo..hi] do
  row:=rows4[k];i:=row[1];j:=row[2];
  if not IsBound(S[i]) then S[i]:=H4Side(small4[1][i]);fi;
  if not IsBound(T[j]) then T[j]:=H4Side(small4[2][j]);fi;
  L:=H4Glue(S[i],T[j],row[3]);
  ans:=H4Apply(L);
  if not ans in rows and ans[1]="open" then Add(reps,[k,ans]);fi;
  Add(rows,ans);
  if k mod 100=0 or k=lo then Print("progress ",k," cpu ",Runtime()-t0," ",Collected(List(rows,r->r[1])),"\n");fi;
 od;
 Print("Done ",lo," ",hi," ",Collected(List(rows,r->r[1]))," reps ",reps,"\n");
end;;
