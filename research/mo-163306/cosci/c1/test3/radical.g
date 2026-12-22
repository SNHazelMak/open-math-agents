SizeScreen([4000,24]);;
OnlyFunctions:=true;;
Read("cosci/c1/gen1/probe.g");;
Rads:=function(G)
  local T,I,C,d,e,ok,R,a,b,J,F,tests,i;
  T:=CharacterTable(G); I:=Irr(T); C:=ConjugacyClasses(T);
  R:=[];
  for a in [0..4] do
    R[a+1]:=[];
    for b in [0,1] do
      d:=2^a;
      if b=0 then e:=Exponent(G); else e:=4*d; fi;
      J:=Filtered(I,chi->chi[1]<=d);
      F:=Indicator(T,J,e);
      ok:=Filtered([1..Length(J)],i->F[i]=J[i][1]);
      tests:=Filtered([1..Length(C)],i->ForAll(ok,j->J[j][i]=J[j][1]));
      R[a+1][b+1]:=Subgroup(G,List(tests,i->Representative(C[i])));
      if Size(R[a+1][b+1])<>Sum(C{tests},Size) then
        R[a+1][b+1]:=NormalClosure(G,R[a+1][b+1]);
      fi;
      Assert(0,Size(R[a+1][b+1])=Sum(C{tests},Size));
    od;
  od;
  Assert(0,R[1][1]=DerivedSubgroup(G));
  return R;
end;;
OrbitCheck:=function(D,M,N,d,x,first,s)
  local X,Y,T,C,F,I,i,chi,cf,cc,ot,img,fy,orb;
  if first then X:=N; Y:=M; else X:=M; Y:=N; fi;
  T:=CharacterTable(D); I:=Irr(T); C:=ConjugacyClasses(T);
  i:=PositionProperty(C,c->x in c);
  F:=FusionConjugacyClasses(D,X);
  cc:=First(Irr(X),chi->chi[1]<=d and chi[F[i]]<>chi[1]);
  Assert(0,cc<>fail and cc[1]=d);
  cf:=ValuesOfClassFunction(cc){F};
  Assert(0,cf in List(I,ValuesOfClassFunction));
  fy:=List(RightTransversal(Y,D),g->List(C,c->PositionProperty(C,z->Representative(c)^g in z)));
  Assert(0,Length(Set(fy,j->cf{j}))=4);
  if first then s[4]:=s[4]+1; else s[5]:=s[5]+1; fi;
end;;
RadMark:=function(P,M,N,G,s)
  local D,R,S,B,C,k,j,v,t,x,m,h,a;
  D:=Intersection(M,N);
  R:=Rads(M); S:=Rads(N); B:=List(G,Rads); C:=List(G,g->Rads(Intersection(g,M)));
  s[1]:=s[1]+1;
  for k in [1..3] do
    for j in [1,2] do
      for v in [1..3] do
        Assert(0,IsSubgroup(B[v][k][j],S[k][j]) and IsSubgroup(S[k][j],B[v][k+1][j]));
        Assert(0,IsSubgroup(R[k][j],C[v][k][j]) and IsSubgroup(C[v][k][j],R[k+1][j]));
        Assert(0,IsSubgroup(B[v][k][j],C[v][k][j]) and IsSubgroup(C[v][k][j],B[v][k+2][j]));
        s[2]:=s[2]+1;
      od;
      if S[k][j]=S[k+2][j] and R[k][j]=R[k+2][j] and Size(S[k][j])=Size(R[k][j]) then
        Assert(0,R[k][j]=S[k][j] and ForAll(B,r->r[k+1][j]=S[k][j]));
        if Size(S[k][j])>1 then s[3]:=s[3]+1; fi;
      fi;
      if ForAll(B,r->r[k][j]=r[k+2][j]) and Size(S[k][j])=Size(R[k][j]) then
        Assert(0,R[k][j]=S[k][j] and ForAll(B,r->r[k][j]=S[k][j]));
        if Size(S[k][j])>1 then s[3]:=s[3]+1; fi;
      fi;
    od;
    if R[k][1]=R[k+1][1] and not IsSubgroup(S[k][1],R[k][1]) then
      x:=First(GeneratorsOfGroup(R[k][1]),z->not z in S[k][1]);
      OrbitCheck(D,M,N,2^(k-1),x,true,s);
    fi;
    if ForAll(B,r->r[k][1]=r[k+1][1]) and not IsSubgroup(R[k][1],S[k][1]) then
      x:=First(GeneratorsOfGroup(S[k][1]),z->not z in R[k][1]);
      OrbitCheck(D,M,N,2^(k-1),x,false,s);
    fi;
  od;
end;;
RadBatch:=function(n)
  local i,P,M,N,t,tt,ms,s,ids;
  s:=[0,0,0,0,0];
  ids:=Set(List([0..299],j->1+QuoInt(j*NrSmallGroups(n),300)));
  for i in ids do
    P:=SmallGroup(n,i);
    if Length(AbelianInvariants(P))<3 or not ForAny(AbelianInvariants(P),a->a mod 4=0) then continue; fi;
    tt:=EvTriples(P); ms:=EvKernelsToC4(P);
    for t in tt[2] do
      N:=t[1]; M:=First(ms,m->Size(ClosureGroup(m,N))=n);
      if M<>fail then RadMark(P,M,N,tt[1]{t[2]},s); break; fi;
    od;
    if s[1]>=6 then break; fi;
  od;
  Print("order ",n," ",s,"\n");
end;;
Print("marks, chains, nontrivial plateau implications, free V, free C4\n");
for ns in [16,32,64,128,256,512] do RadBatch(ns); od;
Print("radicals done\n");
