PofNMap := function(N)
  local F,a,b,z,rels,G,iso,P;
  F:=FreeGroup("a","b","z");; a:=F.1; b:=F.2; z:=F.3;
  rels:=[a^(2*N), b^2, z^N, Comm(a,z), Comm(b,z),
         z^2*a^(-N-4), b*a*b*a*z^(-N/2-1)];
  G:=F/rels; iso:=IsomorphismPcGroup(G); P:=Image(iso);
  return [P,Image(iso,G.1),Image(iso,G.2),Image(iso,G.3)];
end;;
N:=8; r:=PofNMap(N); P:=r[1]; a:=r[2]; b:=r[3]; z:=r[4]; A:=AutomorphismGroup(P);
Word := function(x)
 local i,j,e; for e in [0,1] do for j in [0,1] do for i in [0..2*N-1] do
 if x=a^i*z^j*b^e then return [i,j,e]; fi; od; od; od; return fail; end;;
L:=List(Elements(A),al->[Word(Image(al,a)),Word(Image(al,b)),Word(Image(al,z))]);;
Print("TOTAL ",Length(L),"\n");
for w in Set(List(L,x->[x[1],x[2]])) do
 Print("AB ",w," Z ",Set(List(Filtered(L,x->[x[1],x[2]]=w),x->x[3])),
       " N ",Number(L,x->[x[1],x[2]]=w),"\n");
od;
QUIT_GAP(0);;
