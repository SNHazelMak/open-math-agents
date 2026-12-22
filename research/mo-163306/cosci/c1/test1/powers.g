SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
H4Collect:=function(P,M,N,s)
 local D,X,H,F,U,J,Z,C3,C4,G,a,b,c,q,e,k,z,r,t;
 D:=Intersection(M,N);X:=DerivedSubgroup(P);H:=DerivedSubgroup(M);F:=DerivedSubgroup(N);
 if not (IsSubgroup(Centre(M),H) and IsSubgroup(Centre(N),F)) then return;fi;
 J:=Intersection(H,F); U:=ClosureGroup(H,F); Z:=Centre(P);
 C3:=CommutatorSubgroup(X,P); C4:=CommutatorSubgroup(C3,P);
 Assert(0,IsSubgroup(Centre(D),U) and IsSubgroup(J,CommutatorSubgroup(X,D)));
 Assert(0,Exponent(CommutatorSubgroup(X,D))<=2 and Exponent(C3)<=4 and Exponent(C4)<=2 and IsSubgroup(Z,C4));
 Assert(0,IsSubgroup(Z,FrattiniSubgroup(C3)) and IsSubgroup(Z,Agemo(X,2,2)));
 s[1]:=s[1]+1;
 if Size(C4)>1 then s[2]:=s[2]+1;fi;
 if Exponent(X)>=8 then s[3]:=s[3]+1;fi;
 G:=ShallowCopy(AsList(Pcgs(P))); Append(G,List([1..4],i->Random(P)));
 for a in G do for b in G do
  c:=Comm(b,a);
  z:=(a*b)^4/(a^4*b^4*c^6);
  Assert(0,z in Z and Order(z)<=2 and Comm(b^4,a^4)=c^16);
  Assert(0,(a*b)^8=a^8*b^8*c^28 and (a*b)^16=a^16*b^16*c^120);
  s[4]:=s[4]+1;
  if not IsOne(z) then s[5]:=s[5]+1;fi;
 od;od;
end;;
H4Powers:=function(n,ids)
 local s,i,P,l,M,T,N,t,K;
 s:=[0,0,0,0,0]; K:=0;
 for i in ids do
  P:=SmallGroup(n,i);
  if not (Length(AbelianInvariants(P))>=3 and Maximum(AbelianInvariants(P))>=4) then continue;fi;
  l:=EvKernelsToC4(P);T:=EvTriples(P);K:=K+1;
  for t in T[2] do
   N:=t[1]; M:=First(l,m->Size(ClosureGroup(m,N))=n);
   if M<>fail then H4Collect(P,M,N,s);fi;
   if s[1]>=24 then break;fi;
  od;
  if s[1]>=24 or K>=30 then break;fi;
 od;
 Print(n," ",s,"\n");
end;;
if not IsBound(OnlyPowers) then
for n4 in [16,32,64] do H4Powers(n4,[1..NumberSmallGroups(n4)]);od;
H4Powers(128,Concatenation([696,698,699,1044,1080],[1000..1100]));
H4Powers(256,Concatenation([13875,14226,4689,14044,13632],[10000..10100]));
H4Powers(512,Concatenation([1..250],[10000,25000..205000]));
fi;
