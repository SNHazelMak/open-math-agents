SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
start9:=Runtime();;
phi9:=FrattiniSubgroup;;
third9:=g->ClosureGroup(phi9(phi9(g)),CommutatorSubgroup(phi9(g),g));;
Check9:=function(P,M,N,G,s)
 local A,B,L,D,R,O,U,gs,t,ls,Q,H,F,X,Ks,imgs,r,d;
 s[1]:=s[1]+1;
 A:=phi9(M); B:=phi9(N); L:=phi9(P); D:=Intersection(M,N);
 H:=DerivedSubgroup(M); F:=DerivedSubgroup(N); X:=DerivedSubgroup(P);
 t:=First(GeneratorsOfGroup(N),a->not a^2 in M);
 Assert(0,t^2 in B and not t^2 in A and Index(B,Intersection(B,D))=2);
 if Size(A)=Size(B) then
   s[2]:=s[2]+1;
   Assert(0,Index(L,B)>=2);
   if Index(L,B)=2 then
     s[3]:=s[3]+1;
     Assert(0,A=Intersection(L,D) and IsSubgroup(A,X));
     R:=third9(M);
     Assert(0,IsSubgroup(R,CommutatorSubgroup(A,P)) and
              ForAll(GeneratorsOfGroup(M),a->Comm(a,t^2) in R));
     Assert(0,third9(P)=ClosureGroup(R,t^4));
     if t^4 in R then
       s[4]:=s[4]+1;
       if Size(R)=Size(third9(N)) then
          s[5]:=s[5]+1;
          Assert(0,third9(N)=R and ForAll(G,g->third9(g)=R));
       fi;
     else
       s[6]:=s[6]+1;
       O:=Omega(A,2,1);
       Assert(0,O=Omega(L,2,1));
       if Size(O)=Size(Omega(B,2,1)) then
         s[7]:=s[7]+1;
         Assert(0,O=Omega(B,2,1) and ForAll(G,g->Omega(phi9(g),2,1)=O));
       fi;
     fi;
   fi;
 fi;
 gs:=List(G,g->First(Elements(g),a->not a in N and a^2=One(P)));
 if ForAll(gs,a->a=fail) and Size(Omega(M,2,1))=Size(Omega(N,2,1)) then
   s[8]:=s[8]+1;
   Assert(0,Omega(P,2,1)=Omega(D,2,1));
 fi;
 if fail in gs then return; fi;
 s[9]:=s[9]+1;
 ls:=List(gs,function(a) if a in M then return a; else return a*t^2; fi; end);
 Assert(0,ForAll(ls,a->a in M and a^2 in B));
 imgs:=List(ls,a->ClosureGroup(B,List(GeneratorsOfGroup(N),b->Comm(b,a))));
 Assert(0,imgs=List(G,phi9) and ClosureGroup(imgs[1],imgs[2])=L);
 Assert(0,ForAll([1..3],i->IsSubgroup(B,CommutatorSubgroup(imgs[i],G[i]))));
 Q:=ClosureGroup(B,CommutatorSubgroup(D,M));
 Assert(0,ClosureGroup(A,B)=Q and ClosureGroup(H,B)=Q);
 if ForAny(gs,a->a in M) and not ForAny(Elements(N),a->not a in D and a^2=One(P)) then return; fi;
 U:=ClosureGroup(X,phi9(D));
 Assert(0,IsSubgroup(U,A) and IsSubgroup(U,Group(t^4)) and U=Intersection(L,D));
 Assert(0,ClosureGroup(A,F)=Intersection(Q,D));
 Assert(0,ClosureGroup(A,List(GeneratorsOfGroup(M),u->Comm(u,t)))=ClosureGroup(A,X));
 Assert(0,ClosureGroup(A,List(GeneratorsOfGroup(D),u->Comm(u,t)))=ClosureGroup(A,F));
 if Size(A)<>Size(B) then return; fi;
 s[10]:=s[10]+1;
 Assert(0,Index(Q,B)=2*Index(ClosureGroup(A,F),A) and
          Index(L,B)=2*Index(ClosureGroup(A,X),A));
 if Length(Set(imgs,Size))>1 then return; fi;
 s[11]:=s[11]+1;
 d:=RankPGroup(N); r:=LogInt(Index(imgs[1],B),2);
 Assert(0,r>=1 and 2*r<=d);
 if r=1 then
   s[12]:=s[12]+1;
   Ks:=List(ls,a->Filtered(Elements(N),n->Comm(n,a) in B));
   if Index(L,B)=2 then
     s[13]:=s[13]+1; Assert(0,Length(Set(Ks))=3);
   else
     s[14]:=s[14]+1;
     Assert(0,Length(Set(Ks))=1 and Length(Set(imgs))=3 and Q=L and
              Index(L,B)=4 and d>=4 and Index(ClosureGroup(A,F),A)=2);
   fi;
 fi;
 if d=4 and Index(L,B)>2 then
    s[15]:=s[15]+1;
    if Index(L,B)=4 then
       Assert(0,Q=L and Index(ClosureGroup(A,F),A)=2);
    else
       Assert(0,Index(L,B)=8 and Index(Q,B)=2 and IsSubgroup(A,F));
    fi;
 fi;
end;;
Batch9:=function(n,ids)
 local i,P,M,tr,tt,k,s,j,ms;
 j:=0; s:=List([1..15],a->0);
 for i in ids do
   if Runtime()-start9>130000 then Print("CPU cap before ",n," ",i,"\n"); break; fi;
   P:=SmallGroup(n,i); j:=j+1;
   if not RankPGroup(P) in [3,4] or not ForAny(AbelianInvariants(P),a->a mod 4=0) then continue; fi;
   ms:=EvKernelsToC4(P); tt:=EvTriples(P); k:=0;
   for tr in tt[2] do
     for M in ms do
        if ClosureGroup(M,tr[1])=P then
           Check9(P,M,tr[1],tt[1]{tr[2]},s); k:=k+1;
        fi;
        if k>=8 then break; fi;
     od;
     if k>=8 then break; fi;
   od;
 od;
 Print("order ",n," IDs visited ",j," ",s,"\n");
end;;
if not IsBound(controls9) then
Print("pairs equalRanks maxRank thirdEqual thirdSqueeze strictThird omegaSqueeze commonOmega exterior equalExterior uniform rank1 commonImage commonKernel rank4\n");
for n in [16,32,64,128,256,512] do
 if n<=64 then ids:=[1..NrSmallGroups(n)];
 elif n=128 then ids:=Union(List([0..100],j->1+23*j),[696,1614,1615]);
 elif n=256 then ids:=List([0..60],j->1+901*j);
 else ids:=List([0..42],j->1+239617*j); fi;
 Batch9(n,ids);
od;
Print("CPU ms ",Runtime()-start9," ranks complete\n");
QUIT_GAP(0);
fi;
