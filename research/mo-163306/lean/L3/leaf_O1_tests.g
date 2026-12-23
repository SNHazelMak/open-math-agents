SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Test the terminal comparison, independently of the CD hypotheses.
O1Chain := function(M,N,D,A,f)
  local F,X,F1,X1,Z,n,full,pull;
  pull:=PreImage(f,A);
  Assert(0,IsNormal(M,A) and IsNormal(N,A) and IsSubset(A,Intersection(pull,D)));
  Assert(0,IsSubset(A,CommutatorSubgroup(D,pull)) and IsSubset(A,FrattiniSubgroup(pull)));
  F:=A; X:=D; n:=0; full:=true;
  while true do
    Z:=Image(f,X);
    F1:=Intersection(A,Image(f,F)); X1:=Intersection(D,Z);
    Assert(0,Intersection(A,X1)=F1 and Index(X,X1)<=4);
    Assert(0,IsSubset(F1,CommutatorSubgroup(X1,F)) and IsSubset(F1,FrattiniSubgroup(F)));
    if F1=F then Assert(0,Image(f,F)=F); return [n,full]; fi;
    n:=n+1;
    if Index(F,F1)<>4 then full:=false; fi;
    if full then
      Assert(0,ClosureGroup(X1,A)=D and ClosureGroup(Z,A)=N);
      Assert(0,ClosureGroup(X1,F)=X and Intersection(X1,F)=F1);
      if Intersection(A,Image(f,F1))=F1 then
        Assert(0,Intersection(X,pull)=F1);
        Assert(0,IsNormal(X,F1) and IsElementaryAbelian(F/F1));
        Assert(0,Size(FrattiniSubgroup(N/A))=Size(FrattiniSubgroup(D/A)));
        Assert(0,AbelianInvariants(N/A)=SortedList(Concatenation(AbelianInvariants(D/A),[2,2])));
      fi;
    fi;
    F:=F1; X:=X1;
  od;
end;;

# Keep the middle image but replace N/D by a plane so all lengths can occur.
O1Local := function(n)
  local P,E,g,Y,A,D,M,N,src,dst,f,HM,HN,base;
  P:=DirectProduct(DihedralGroup(IsPcGroup,8),ElementaryAbelianGroup(IsPcGroup,2^(2*n+6)));
  E:=Embedding(P,2); Y:=Image(Embedding(P,1));
  g:=List(GeneratorsOfGroup(Source(E)),x->Image(E,x));
  # g1 is stable, g2,g3 are the first plane; then n planes and three spare bits.
  base:=GeneratorsOfGroup(Y);
  A:=Subgroup(P,Concatenation([g[1]],g{[4..2*n+3]}));
  D:=ClosureGroup(ClosureGroup(A,Y),g[2*n+4]);
  HM:=ClosureGroup(A,Group(g[2],g[3]));
  M:=ClosureGroup(D,HM);
  src:=Concatenation(base,g{[1..2*n+4]});
  dst:=Concatenation(base,[g[1]],g{[4..2*n+6]});
  N:=Subgroup(P,dst);
  f:=GroupHomomorphismByImages(M,N,src,dst);
  Assert(0,f<>fail and IsBijective(f));
  HN:=Image(f,HM);
  Assert(0,Intersection(D,HM)=A and IsSubset(HN,A) and Index(HN,Intersection(D,HN))=2);
  Assert(0,O1Chain(M,N,D,A,f)=[n,true]);
end;;
for o1n in [0..5] do O1Local(o1n); od;
Print("Middle-image controls, elementary quotient: lengths 0 through 5 passed\n");

# On actual isomorphic Case-2 pairs check the first-escape correction and
# the chain inequalities whenever a section A meets their local assumptions.
O1Small := function(order)
  local count,i,P,subs,M,N,D,f,S,T,e,k,I,d,y,A,H,theta,chain,pull,seen;
  count:=[0,0,0,0,0,0,0];
  for i in [1..NrSmallGroups(order)] do
    P:=SmallGroup(order,i);
    if IsAbelian(P) then continue; fi;
    subs:=Filtered(NormalSubgroups(P),X->Index(P,X)=4);
    for M in Filtered(subs,X->IsCyclic(P/X)) do
      for N in Filtered(subs,X->not IsCyclic(P/X)) do
        D:=Intersection(M,N);
        if Index(M,D)<>4 or IdGroup(M)<>IdGroup(N) then continue; fi;
        f:=IsomorphismGroups(M,N); count[1]:=count[1]+1;
        S:=Subgroup(D,Filtered(Elements(Centre(D)),z->z^2=One(D)));
        seen:=[]; T:=S; k:=0;
        while IsSubset(D,T) and not T in seen do
          Add(seen,T); T:=Image(f,T); k:=k+1;
        od;
        if not IsSubset(D,T) then
          count[2]:=count[2]+1;
          if k>1 then count[3]:=count[3]+1; fi;
          e:=First(Elements(T),z->not z in D);
          I:=Filtered(Elements(D),x->x^2=One(D) and ForAll(seen,B->x in Centralizer(D,B)));
          for d in I do
            y:=Image(f,d);
            if not y in D then y:=y*e; count[4]:=count[4]+1; fi;
            Assert(0,y in I);
          od;
        fi;
        for A in NormalSubgroups(D) do
          if Size(A)=1 or not IsNormal(M,A) or not IsNormal(N,A) then continue; fi;
          pull:=PreImage(f,A);
          if not IsSubset(A,Intersection(D,pull)) then continue; fi;
          if not IsSubset(D,T) and IsSubset(A,Last(seen)) then
            H:=ClosureGroup(A,Image(f,A));
            theta:=Set(I,x->RightCoset(H,x));
            Assert(0,Length(theta)=Length(Set(I,x->RightCoset(A,x))));
            Assert(0,IsSubset(A,Intersection(D,T)));
            count[5]:=count[5]+1;
          fi;
          if not IsSubset(A,CommutatorSubgroup(D,pull)) or not IsSubset(A,FrattiniSubgroup(pull)) then continue; fi;
          chain:=O1Chain(M,N,D,A,f);
          if chain[1]>0 then
            count[6]:=count[6]+1; Assert(0,not chain[2]);
            if chain[1]>1 then count[7]:=count[7]+1; fi;
          fi;
        od;
      od;
    od;
  od;
  Print(order,": ",count,"\n");
end;;
Print("pairs, escapes, late escapes, corrections, coset checks, positive chains, longer chains\n");
for o1n in [16,32,64] do O1Small(o1n); od;
QUIT;
