capms:=420000;;
Read("aletheia/r9_no/verify/r2_head.g");;
# Review-2 screen. Tier "w": Case 2 (MN=P), |Phi(M)|=|Phi(N)|. Tier "i": additionally IdGroup(M)=IdGroup(N).
# Claims are tested only under hypotheses that their written proofs actually use.
Tst:=function(tier,nm,cond,info) Chk(Concatenation(tier,":",nm),cond,info); end;;
Test2:=function(P,M,N,tier,info)
 local D,A,B,L,H,F,X,Z0,t,W,reps,Gs,gv,g,v,EB,Is,S,Sd,tauM,tauD,XZ,inv,invND,invMD,rks,dW,s,img,u;
 D:=Intersection(M,N); A:=Fr(M); B:=Fr(N); L:=Fr(P); H:=DerivedSubgroup(M);
 F:=DerivedSubgroup(N); X:=DerivedSubgroup(P); Z0:=Fr(D);
 t:=First(GeneratorsOfGroup(N),a->not a^2 in M);
 if t=fail then t:=First(Elements(N),a->not a^2 in M); fi;
 Inc(Concatenation(tier,":configs"));
 Tst(tier,"T2.LBge2",IsSubgroup(B,Group(t^2)) and not t^2 in A and Index(L,B)>=2 and IsSubgroup(D,A),info);
 W:=UU(M);
 if Index(L,B)=2 then
   Tst(tier,"T2.struct",A=Intersection(L,D) and L=ClosureGroup(A,t^2) and IsSubgroup(A,X)
       and IsSubgroup(W,CommutatorSubgroup(L,P)) and UU(P)=ClosureGroup(W,t^4),info);
   if not t^4 in W then Tst(tier,"T2.Omega",Omega(L,2,1)=Omega(A,2,1),info); fi;
 fi;
 reps:=Filtered(List(RightTransversal(M,D)),x->not x in D);
 Gs:=List(reps,x->ClosureGroup(N,x));
 gv:=List(reps,u->First(RightCoset(N,u),g->g^2=One(P)));
 if fail in gv then return; fi;
 Inc(Concatenation(tier,":exterior3"));
 EB:=ClosureGroup(D,B);
 Is:=List(gv,g->ClosureGroup(B,List(GeneratorsOfGroup(N),n->Comm(n,g))));
 Sd:=ClosureGroup(B,Concatenation(List(gv,g->List(GeneratorsOfGroup(D),d->Comm(d,g)))));
 dW:=LogInt(Index(N,B),2); rks:=List(Is,I->LogInt(Index(I,B),2)); s:=LogInt(Index(L,B),2);
 Tst(tier,"L3.core",Index(N,EB)=2 and ForAll([1..3],v->Is[v]=Fr(Gs[v]) and IsSubgroup(EB,Is[v]))
     and ClosureGroup(Is[1],Concatenation(List(Is,GeneratorsOfGroup)))=L and ForAll(rks,r->2*r<=dW),info);
 Tst(tier,"L3.S",Sd=ClosureGroup(H,B) and Sd=ClosureGroup(A,B) and Sd=ClosureGroup(B,CommutatorSubgroup(D,M)) and Sd<>B,info);
 Tst(tier,"L3.lifts",ForAll(gv,g->(not (g in M))=(g*t^2 in M)) and ForAll(gv,g->g in ClosureGroup(M,t^2)),info);
 invND:=ForAny(Difference(Elements(N),Elements(D)),x->x^2=One(P));
 invMD:=ForAny(Difference(Elements(M),Elements(D)),x->x^2=One(P));
 if invND or not invMD then
   Inc(Concatenation(tier,":P3a.hyp"));
   XZ:=ClosureGroup(X,Z0);
   tauM:=ClosureGroup(A,List(GeneratorsOfGroup(M),m->Comm(m,t)));
   tauD:=ClosureGroup(A,List(GeneratorsOfGroup(D),m->Comm(m,t)));
   Tst(tier,"P3a.all",t^4 in XZ and t^4 in ClosureGroup(A,F) and IsSubgroup(XZ,A)
       and Intersection(L,D)=XZ and XZ=ClosureGroup(X,A) and Intersection(ClosureGroup(A,B),D)=ClosureGroup(A,F)
       and tauM=ClosureGroup(X,A) and tauD=ClosureGroup(F,A)
       and Index(L,B)=2*Index(tauM,A) and Index(Sd,B)=2*Index(tauD,A),info);
 fi;
 if Intersection(B,D)=F then
   Inc(Concatenation(tier,":L6.hyp"));
   Tst(tier,"L6.ids",IsSubgroup(ClosureGroup(H,F),A) and ClosureGroup(X,B)=L
       and Intersection(ClosureGroup(H,B),D)=ClosureGroup(H,F)
       and ForAll([1..3],v->ClosureGroup(DerivedSubgroup(Gs[v]),B)=Fr(Gs[v])),info);
 fi;
 if Length(Set(rks))=1 and rks[1]>0 and s>=2 then
   Inc(Concatenation(tier,":L4.hyp"));
   Tst(tier,"L4.dimW",dW>=4,info);
   if dW=4 then
     Inc(Concatenation(tier,":L4.dim4"));
     if s=2 then Tst(tier,"L4.plane",Sd=L and ForAll(gv,g->IsSubgroup(B,CommutatorSubgroup(Sd,Group(g))))
                 and (rks[1]=1 or ForAll(Is,I->I=Sd)),info);
     else Tst(tier,"L4.regular",s=3 and rks[1]=2 and LogInt(Index(Sd,B),2)=1,info); fi;
   fi;
 fi;
end;;
ids:=0;; capped:=false;; plan:=[[16,1],[32,1],[64,1],[128,1],[256,5]];;
for pr in plan do
  o:=pr[1]; nid:=0;
  for i in [1,1+pr[2]..1+pr[2]*QuoInt(NumberSmallGroups(o)-1,pr[2])] do
    if Runtime()-start>capms then capped:=true; break; fi;
    P:=SmallGroup(o,i); nid:=nid+1; ids:=ids+1;
    if IsAbelian(P) or RankPGroup(P)<3 then continue; fi;
    Ms:=MList(P); if Ms=[] then continue; fi;
    Ns:=NList(P); phN:=List(Ns,x->Size(Fr(x)));
    for M in Ms do
      KM:=ClosureGroup(M,Fr(P)); pM:=Size(Fr(M)); idM:=fail;
      for j in [1..Length(Ns)] do
        if IsSubgroup(KM,Ns[j]) or phN[j]<>pM then continue; fi;
        Test2(P,M,Ns[j],"w",[o,i,j]);
        if o<=256 then
          if idM=fail then idM:=IdGroup(M); fi;
          if IdGroup(Ns[j])=idM then Test2(P,M,Ns[j],"i",[o,i,j]); fi;
        fi;
      od;
    od;
  od;
  Print("order ",o," stride ",pr[2]," IDs visited ",nid," of ",NumberSmallGroups(o)," CPU ms ",Runtime()-start,"\n");
  if capped then break; fi;
od;
Print("counts ",counts,"\n");
Print("total IDs visited ",ids," capped ",capped," failures ",Length(fails),"\n");
Print("first failures ",fails{[1..Minimum(10,Length(fails))]},"\n");
Print("CPU ms ",Runtime()-start," review2_screen complete\n");
QUIT_GAP(0);



