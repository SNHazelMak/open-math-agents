SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Require := function(flag, tag, data)
  if not flag then
    Print("FAIL ", tag, " ", data, "\n");
  fi;
end;;
Profile := elements -> Collected(List(elements, Order));;

Scan := function(n, ids)
  local id,P,cl,A,f,Ms,Ns,N,M,Gs,K,D,PG,PX,PM,PN,G,X,i,x,m,r,t,va,vb,
        tau,Es,Q,EM,EN,ab,tag,iso,gid,z,stat,u,v,w,a,b,c,Ps,fp,ranges,DN;
  stat := rec(groups:=0, case1:=0, case2:=0, prof1:=0, prof2:=0,
              prof2same:=0, prof2pair:=0, prof2distinct:=0, actual1:=0, actual2:=0,
              actual1distinct:=0, actual2aballsame:=0, actual2abelianN:=0,
              actual2class2d3:=0, class2d3:=0, witness:=0);
  for id in ids do
    P := SmallGroup(n,id); stat.groups := stat.groups+1; tag:=[n,id];
    A := P/DerivedSubgroup(P);
    if Exponent(A)<4 then continue; fi;
    f := NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
    Ms := Set(List(GQuotients(A,CyclicGroup(4)),q->PreImage(f,Kernel(q))));
    Ns := Set(List(GQuotients(A,ElementaryAbelianGroup(4)),q->PreImage(f,Kernel(q))));
    if IsEmpty(Ms) or IsEmpty(Ns) then continue; fi;
    Ps := AsList(P); PX := Profile(Ps); cl := NilpotencyClassOfGroup(P);
    fp := FrattiniSubgroup(P);
    PM := List(Ms,H->Profile(AsList(H)));
    for N in Ns do
      Q:=NaturalHomomorphismByNormalSubgroup(P,N);
      # The three nonidentity quotient elements generate the three lines.
      Gs:=List(Filtered(AsList(Image(Q)),x->not IsOne(x)),x->PreImage(Q,Group(x)));
      PN:=Profile(AsList(N)); PG:=List(Gs,H->Profile(AsList(H)));
      DN:=DerivedSubgroup(N);
      Require(Length(Set(Gs))=3 and Set(Concatenation(List(Gs,AsList)))=Set(Ps)
        and ForAll(Combinations(Gs,2),pair->Intersection(pair[1],pair[2])=N),
        "Lemma1",tag);
      Require(ForAll(PX,p->Sum(PG,pG->Sum(Filtered(pG,l->l[1]=p[1]),l->l[2]))
                    =p[2]+2*Sum(Filtered(PN,l->l[1]=p[1]),l->l[2])),
        "Lemma1-profile",tag);
      ab:=List(Gs,AbelianInvariants);
      for G in Gs do
        x:=First(AsList(G),z->not z in N);
        Require(Index(G,DerivedSubgroup(G))*Size(DN)=2*Number(AsList(N),z->Comm(z,x) in DN),
          "new-abelianization-size",tag);
      od;
      for i in [1..Length(Ms)] do
        M:=Ms[i]; D:=Intersection(M,N);
        K:=ClosureGroup(M,fp);
        Require(Index(P,K)=2 and IsSubgroup(K,M)
          and ForAll(Difference(Ps,AsList(K)),x->x^2 in K and not x^2 in M and x^4 in M and Order(x) mod 4=0),
          "Lemma2",tag);
        if IsSubgroup(K,N) then
          stat.case1:=stat.case1+1;
          Require(ClosureGroup(M,N)=K and K in Gs and IdGroup(P/D)=[8,2]
            and Index(M,D)=2 and Index(N,D)=2
            and ForAll(Filtered(Gs,G->G<>K),G->IdGroup(G/D)=[4,1]
              and ForAll(Difference(AsList(G),AsList(N)),x->x^2 in N and not x^2 in D)),
            "Lemma3-case1",tag);
          if PM[i]<>PN then continue; fi;
          stat.prof1:=stat.prof1+1;
          Require(ForAll([1..3],z->Gs[z]=K or PG[z]<>PG[Position(Gs,K)]),"Theorem4",tag);
          if IdGroup(M)=IdGroup(N) then
            stat.actual1:=stat.actual1+1;
            gid:=List(Gs,IdGroup);
            if Length(Set(gid))=3 then
              stat.actual1distinct:=stat.actual1distinct+1;
              if stat.actual1distinct=1 then Print("CASE1ALLDISTINCT ",tag," ",gid,"\n"); fi;
            fi;
          fi;
          continue;
        fi;
        stat.case2:=stat.case2+1;
        Require(ClosureGroup(M,N)=P and not K in Gs and IdGroup(P/D)=[16,10]
          and IdGroup(M/D)=[4,2] and IdGroup(N/D)=[4,1] and IsSubgroup(Intersection(K,N),fp),
          "Lemma3-case2-and-Lemma6",tag);
        Require(ForAll(Ps,x->(x in K and x^2 in D) or (not x in K and x^2 in N and not x^2 in D)),
          "Lemma6-squares",tag);
        if cl<=2 and Index(P,fp)=8 then
          stat.class2d3:=stat.class2d3+1;
          a:=First(AsList(N),x->not x^2 in D);
          b:=First(AsList(M),x->not x in D);
          c:=First(AsList(M),x->not x in ClosureGroup(D,b));
          u:=Comm(a,b); v:=Comm(a,c); w:=Comm(b,c);
          Require(P=Group(a,b,c) and DerivedSubgroup(P)=Group(u,v,w)
            and DerivedSubgroup(M)=Group(u^4,v^4,w)
            and DerivedSubgroup(N)=Group(u^2,v^2,w^4)
            and Set(List(Gs,DerivedSubgroup))=Set([Group(u,v^2,w^2),Group(v,u^2,w^2),Group(u*v,u^2,v^2,w^2)]),
            "class-2-formula",tag);
        fi;
        if PM[i]<>PN then continue; fi;
        stat.prof2:=stat.prof2+1;
        if IdGroup(M)=IdGroup(N) then
          stat.actual2:=stat.actual2+1;
          if IsAbelian(N) then
            stat.actual2abelianN:=stat.actual2abelianN+1;
            Require(IsAbelian(K),"abelian-kernels-imply-abelian-K",tag);
          fi;
          if cl<=2 and Index(P,fp)=8 then
            stat.actual2class2d3:=stat.actual2class2d3+1;
            Require(IsAbelian(P) or Length(Set(List(Gs,H->AbelianInvariants(DerivedSubgroup(H)))))>1,
              "class-2 d=3 derived obstruction",tag);
          fi;
          if Length(Set(ab))=1 then
            stat.actual2aballsame:=stat.actual2aballsame+1;
            if stat.actual2aballsame=1 then Print("CASE2ACTUALABALLSAME ",tag," ",List(Gs,IdGroup),"\n"); fi;
          fi;
        fi;
        if Length(Set(PG))=2 then stat.prof2pair:=stat.prof2pair+1; fi;
        if Length(Set(PG))=3 then stat.prof2distinct:=stat.prof2distinct+1; fi;
        if Length(Set(PG))<>1 then continue; fi;
        stat.prof2same:=stat.prof2same+1;
        m:=Minimum(List(Difference(Ps,AsList(N)),Order));
        ranges:=[Difference(AsList(N),AsList(D)),Difference(AsList(M),AsList(D))];
        Require(ForAll(Concatenation(ranges),x->Order(x)>=m) and ForAll(Ps,x->Order(x)>=m or x in D)
          and ForAll(Difference(Ps,AsList(K)),x->Order(x)>=2*m),"Lemma7ab",tag);
        Es:=Filtered(Ps,x->Order(x)<=m);
        Require(Size(Group(Es))>Length(Es),"new-minimum-torsion-obstruction",tag);
        Es:=Filtered(Ps,x->Order(x)=m and not x in N);
        t:=List(Gs,G->Number(Es,x->x in G));
        va:=List(Gs,G->Number(Es,x->x in G and x in M));
        vb:=List(Gs,G->Number(Es,x->x in G and x in K and not x in M));
        tau:=Number(ranges[1],x->Order(x)=m and x in K);
        Require(Length(Set(t))=1 and t[1]>0 and ForAll(Es,x->x in K) and va+vb=t
          and tau=Sum(va) and Length(Es)=3*t[1] and Length(Es)=tau+Sum(vb),"Lemma7cd",tag);
        Require(not IsAbelian(K),"new abelian-K obstruction",tag);
        Print("PROFILE2SAME ",tag," M=",IdGroup(M)," N=",IdGroup(N)," G=",List(Gs,IdGroup),
          " Gab=",ab," Mab=",AbelianInvariants(M)," Nab=",AbelianInvariants(N),
          " class=",cl," |Frattini quotient|=",Index(P,fp)," Pab=",AbelianInvariants(P)," min=",m,"\n");
        if IdGroup(M)=IdGroup(N) and Length(Set(List(Gs,IdGroup)))=1 then
          stat.witness:=stat.witness+1;
          Print("WITNESS ",tag,"\n");
        fi;
      od;
    od;
  od;
  Print("SUMMARY ",n," ",stat,"\n");
end;;

Scan(8,[1..NrSmallGroups(8)]);
Scan(16,[1..NrSmallGroups(16)]);
Scan(32,[1..NrSmallGroups(32)]);
Scan(64,[1..NrSmallGroups(64)]);
Scan(128,[696,1614,1615]);
Scan(256,[1..64]);
QUIT;
