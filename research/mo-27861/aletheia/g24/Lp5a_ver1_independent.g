Read("../screenlib.g");; ScreenSelfTest();;
SetPrintFormattingStatus("*stdout*",false);;
vOmega:=function(G,p)
  return Subgroup(G,Filtered(Elements(Centre(G)),x->x^p=One(G)));
end;;
vMax:=function(G,p)
  local T,U,m;
  T:=SylowSubgroup(G,p);
  if Size(T)=1 then return [T]; fi;
  U:=List(ConjugacyClassesSubgroups(LatticeByCyclicExtension(T,IsElementaryAbelian)),Representative);
  m:=Maximum(List(U,Size));
  return Filtered(U,H->Size(H)=m);
end;;
vStats:=[0,0,0,0,0,0,0,0];;
vCheck:=function(n,i,p)
  local P,ZP,S,F,d,s,r,Q,A,a,rq,aq,ap,b,delta,phi,Ts,rho,zc,G,E,B,C,
        T,gens,autos,rankC,cen,K,why,allQ;
  why:=function(cond,msg)
    if not cond then ScreenFail(Concatenation(String([n,i])," ",msg)); fi;
  end;
  P:=SmallGroup(n,i); F:=FrattiniSubgroup(P); ZP:=Centre(P); S:=vOmega(P,p);
  d:=LogInt(Index(P,F),p); s:=LogInt(Index(ClosureGroup(F,S),F),p);
  r:=LogInt(Size(S),p); phi:=NaturalHomomorphismByNormalSubgroup(P,ZP);
  Q:=Image(phi); allQ:=vMax(Q,p); rq:=LogInt(Size(vOmega(Q,p)),p);
  aq:=LogInt(Size(allQ[1]),p); a:=LogInt(Size(vMax(P,p)[1]),p);
  rankC:=(d-s)*r; b:=aq+rankC-rq; delta:=aq-a+r;
  Ts:=Subgroup(P,Filtered(Elements(P),g->ForAll(Elements(P),x->Comm(g,x) in S)));
  why(Ts=PreImage(phi,vOmega(Q,p)),"second centre");
  K:=Centralizer(P,Ts);
  rho:=LogInt(Index(ClosureGroup(F,K),F),p);
  zc:=LogInt(Index(ClosureGroup(F,ZP),F),p);
  why(delta>=0 and aq>=rq and rq<=(d-rho)*r,"lower or upper constraints");
  A:=AutSucc(P); vStats[1]:=vStats[1]+1;
  if Size(SylowSubgroup(A,p))>128 then return; fi;
  ap:=LogInt(Size(vMax(A,p)[1]),p);
  vStats[2]:=vStats[2]+1;
  if not IsPGroup(A) then vStats[3]:=vStats[3]+1; fi;
  if s>0 then vStats[4]:=vStats[4]+1; fi;
  why(ap>=b,"A");
  if s=0 and ap<=a then
    vStats[5]:=vStats[5]+1;
    Print("B applicable ",[n,i]," [a,ap,b,d,r,delta,rq,rho,zc] ",[a,ap,b,d,r,delta,rq,rho,zc],"\n");
    why(rq>=(d-1)*r+delta and a>=d*r,"B1,4");
    why(rho<=1 and (rho=0 or (delta=0 and rq=(d-1)*r)),"B2");
    why(zc<=1 and (zc=0 or IsSubgroup(ClosureGroup(F,ZP),K)),"B3");
  fi;
  if not (s=0 and IsPGroup(A) and NilpotencyClassOfGroup(P)>=3) then return; fi;
  if b<a then Print("deficit ",[n,i]," [a,ap,b,d,r,delta,rq] ",[a,ap,b,d,r,delta,rq],"\n"); fi;
  G:=AutomorphismGroup(P);
  gens:=GeneratorsOfGroup(P);
  autos:=Filtered(Elements(G),f->f^p=One(G));
  C:=Subgroup(G,Filtered(autos,f->ForAll(gens,x->x^-1*Image(f,x) in S)));
  why(Size(C)=p^rankC and IsElementaryAbelian(C),"shifts");
  for E in allQ do
    T:=PreImage(phi,E);
    B:=ClosureGroup(C,Subgroup(G,List(GeneratorsOfGroup(T),x->InnerAutomorphism(P,x))));
    why(IsElementaryAbelian(B) and Size(B)=p^b,"elementary product");
    cen:=Filtered(autos,f->ForAll(GeneratorsOfGroup(B),g->f*g=g*f));
    why(ForAll(cen,f->ForAll(gens,x->x^-1*Image(f,x) in F) and
            ForAll(GeneratorsOfGroup(S),x->Image(f,x)=x)),"centralizer on V,S");
    vStats[6]:=vStats[6]+1;
    if [n,i]=[64,32] then
      Print("64#32 preimage ",StructureDescription(T)," [|B|, #centralizing involutions + 1] ",
            [Size(B),Length(cen)],"\n");
    fi;
    if Length(cen)=Size(B) then
      vStats[7]:=vStats[7]+1;
      if b<ap then vStats[8]:=vStats[8]+1; fi;
      if vStats[7]<=5 or b<ap then
        Print("maximal product ",[n,i]," [a,ap,b,order A,order Z,rank E,order p-torsion set] ",
              [a,ap,b,Size(A),Size(ZP),aq,Length(cen)]," preimage ",StructureDescription(T),"\n");
      fi;
    fi;
  od;
end;;
for vv in [1,2,4,8,16,32,3,9,27,81,5,25,125] do
  for vi in [1..NrSmallGroups(vv)] do
    if vv=1 then vCheck(1,vi,2); else vCheck(vv,vi,FactorsInt(vv)[1]); fi;
  od;
  Print("through ",vv," [cases,exact,mixed,s>0,B,products,maximal,maximal-not-maximum] ",vStats,"\n");
od;
for vi in [32,46] do vCheck(64,vi,2); od;
Print("final [cases,exact,mixed,s>0,B,products,maximal,maximal-not-maximum] ",vStats,"\n");
ScreenPass();
