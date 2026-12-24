SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Reviewer screen for leaf_O6_line_evenEven_s1_big_draft.md, setup facts and (2),
# on the L3 s1/s2 controls (not witnesses; same construction as L3/leaf_O6_check.g).
Screen := function(mode)
    local a,c,P,n,g,E,M,N,D,G,h,H,B,C,I,A,HM,HH,KK,R,W,U,S,Z,F,f,L,tight,cd,
          TM,TN,k,t,y,e,av,ks,zs,lam,i,ok,u,x,par,Y,V,Kv,Hv,cs,mem,nE,nO,Jv,X;
    n:=14; if mode="s1" then n:=15; fi;
    a:=GeneratorsOfGroup(FreeGroup(n)); c:=SingleCollector(a,2);
    SetPower(c,1,a[2]);
    SetConjugate(c,6,1,a[6]*a[7]); SetConjugate(c,7,1,a[7]*a[14]);
    SetConjugate(c,6,2,a[6]*a[14]);
    if mode="s1" then
        SetConjugate(c,9,1,a[9]*a[15]); SetConjugate(c,6,5,a[6]*a[13]*a[14]);
    else
        SetConjugate(c,9,1,a[9]*a[11]);
    fi;
    SetConjugate(c,8,3,a[8]*a[11]*a[12]);
    SetConjugate(c,6,4,a[6]*a[13]); SetConjugate(c,8,4,a[8]*a[11]);
    SetConjugate(c,9,4,a[9]*a[11]);
    SetConjugate(c,9,5,a[9]*a[11]); SetConjugate(c,10,5,a[10]*a[12]);
    P:=GroupByRws(c); g:=Pcgs(P);
    t:=g[1]; e:=t^2; y:=g[5]; h:=[g[3],g[4],g[3]*g[4]*y];
    E:=Subgroup(P,g{[6..n]}); D:=ClosureGroup(E,y);
    M:=ClosureGroup(D,Subgroup(P,h{[1,2]})); N:=ClosureGroup(D,t);
    G:=List(h,x->ClosureGroup(N,x));
    f:=NaturalHomomorphismByNormalSubgroup(P,E);
    L:=List(AllSubgroups(Image(f)),V->PreImage(f,V));
    tight:=Filtered(L,V->Index(V,E)=Index(E,Centralizer(E,V)));
    cd:=function(X) local J,Y;
        J:=E; for Y in tight do if IsSubset(X,Y) then J:=ClosureGroup(J,Y); fi; od;
        return [J,Centralizer(X,J)]; end;
    A:=cd(D)[1]; HM:=cd(M)[1]; C:=cd(M)[2]; H:=cd(N)[1]; B:=cd(N)[2];
    HH:=List(G,X->cd(X)[1]); KK:=List(G,X->cd(X)[2]); I:=Intersection(C,B);
    R:=Omega(Centre(P),2,1); W:=Omega(Centre(N),2,1); U:=Omega(Centre(M),2,1);
    # Lemma J screen (L6 b draft)
    for i in [1..3] do
        Kv:=KK[i]; Hv:=HH[i];
        cs:=Filtered(AsList(Hv),x->not x in Kv and x^2 in Kv and Index(Hv,Centralizer(Hv,x))=2);
        mem:=Set(cs,x->ClosureGroup(Kv,x));
        nE:=Number(mem,X->IsSubset(E,X)); nO:=Length(mem)-nE;
        Jv:=Hv; for X in mem do Jv:=Intersection(Jv,Centralizer(G[i],X)); od;
        if nE>=2 then Assert(0,IsSubset(A,Jv) and ((Jv=A)=(nO=0))); fi;
        if nE=1 then Assert(0,IsSubset(H,Jv) and ((Jv=H)=(nO=0)));
            Assert(0,ForAll(cs,x->x in E or x in H)); fi;
        Print(mode," line ",i," nE=",nE," nout=",nO," |J|=",Size(Jv)," |A|=",Size(A)," J=A:",Jv=A,"\n");
    od;
end;;
Screen("s1");
Screen("s2");
QUIT;
