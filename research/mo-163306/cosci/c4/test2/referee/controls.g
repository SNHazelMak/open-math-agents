SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Candidate:=fail;;
Read("../../../../evolve/evaluate.g");;
ERef:=g->Subgroup(g,Filtered(AsList(Centre(g)),x->x^2=One(g)));;
LiftRef:=function(g,r)
  local f;
  f:=NaturalHomomorphismByNormalSubgroup(g,r);
  return PreImage(f,ERef(Image(f)));
end;;
InvRef:=g->[AbelianInvariants(g),List(LowerCentralSeries(g),Size),AbelianInvariants(Centre(g)),Size(FrattiniSubgroup(g))];;
Audit:=function(name,P)
  local max,cheap,R,b,s,ms,mi,rows,stat,ij,N,G,ids,n,common,eq,esc,t,F,k,vals,A,H,j,typ,ok,W,r,d,phi,der,g3,z,cert,fc,cn,gs,idx,len,good,gamma,m,cases;
  if not IsPcGroup(P) then P:=Image(IsomorphismPcGroup(P)); fi;
  R:=ERef(P); max:=MaximalSubgroups(P); cheap:=List(max,InvRef);
  b:=List(max,ERef); s:=List([1..Length(max)],j->LiftRef(max[j],b[j]));
  ms:=EvKernelsToC4(P); mi:=List(ms,InvRef);
  rows:=[]; stat:=[0,0,0,0,0,0,0,0,0]; cases:=[];
  for ij in Combinations([1..Length(max)],2) do
    N:=Intersection(max[ij[1]],max[ij[2]]);
    ids:=Filtered([1..Length(max)],j->IsSubset(max[j],N));
    if ids{[1,2]}<>ij then continue; fi;
    G:=max{ids}; stat[1]:=stat[1]+1;
    common:=ForAll(b{ids},a->a=R);
    W:=ERef(N);
    if IsSubset(W,R) and Centralizer(P,N)=Centre(N) then
      r:=Size(W)/Size(R); d:=Size(W)/Size(b[ids[1]]);
      if r=2 and Length(Set(b{ids},Size))=1 then Assert(0,common); fi;
      if r=4 and d=2 and Length(Set(b{ids},Size))=1 then
        phi:=ForAll(ids,j->Intersection(b[j],FrattiniSubgroup(max[j]))=R);
        der:=ForAll(ids,j->Intersection(b[j],DerivedSubgroup(max[j]))=R);
        Add(cases,[phi,der]);
      fi;
    fi;
    if common then
      Assert(0,IsSubset(N,R)); stat[2]:=stat[2]+1;
      vals:=s{ids}; k:=1; t:=R;
      gamma:=LowerCentralSeries(N); F:=TrivialSubgroup(P);
      if Length(gamma)>=3 then F:=gamma[3]; fi;
      while true do
        A:=LiftRef(N,t); stat[3]:=stat[3]+1;
        for H in vals do
          Assert(0,IsSubset(A,Intersection(H,N)));
          if not IsSubset(N,H) then Assert(0,Size(H)=2*Size(A) and Intersection(H,N)=A); fi;
        od;
        esc:=List(vals,a->not IsSubset(N,a));
        eq:=Length(Set(vals,Size))=1;
        Assert(0,not eq or Length(Set(esc))=1);
        if eq and esc[1] then
          ok:=IsSubset(F,CommutatorSubgroup(t,P)) and ForAll(GeneratorsOfGroup(t),x->x^2 in F);
          if ok then
            stat[4]:=stat[4]+1;
            for H in vals do
              Assert(0,IsSubset(F,CommutatorSubgroup(CommutatorSubgroup(H,P),P)));
            od;
            if k=1 then stat[5]:=stat[5]+1; fi;
          fi;
        fi;
        if Length(Set(vals))>1 or esc[1] then break; fi;
        t:=vals[1]; k:=k+1; vals:=List(G,g->LiftRef(g,t));
      od;
    fi;
    good:=Length(Set(cheap{ids}))=1;
    if good then stat[6]:=stat[6]+1; fi;
    typ:=InvRef(N); n:=Number([1..Length(ms)],j->mi[j]=typ and Size(Intersection(ms[j],N))*16=Size(P));
    stat[7]:=stat[7]+n;
    if good and n>0 then stat[8]:=stat[8]+n; fi;
    if good or n>0 then
      z:=List(s{ids},a->Index(a,Intersection(N,a)));
      Add(rows,[good,n,common,SortedList(List(b{ids},Size)),SortedList(List(s{ids},Size)),SortedList(z),Length(Set(s{ids}))]);
    fi;
  od;
  Print("FILE ",name," ",Size(P)," ",stat," CJ ",Collected(cases)," ROWS ",Collected(rows),"\n");
end;;
for nm in ["aletheia/r9_yes/cand_R53066.g","cosci/c1/test1/cand_stem.g","aletheia/r8_yes/cand_128_1621.g","aletheia/r8_yes/cand_256_53064.g","aletheia/r9_yes/cand_Q256.g","aletheia/r9_yes/cand_Q128.g","aletheia/r8_yes/cand_256_53089.g","aletheia/r8_yes/cand_chain_22.g","aletheia/r8_yes/cand_chain_24.g","aletheia/r8_yes/cand_chain_42.g","aletheia/r8_yes/cand_chain_44.g","cosci/c1/test1/cand_cross.g","cosci/c1/test3/cand_axis1.g","cosci/c1/test3/cand_axis2.g","cosci/c1/test3/cand_h1weak.g"] do
  Read(Concatenation("../../../../",nm));
  Audit(nm,Candidate());
od;
Print("DONE\n");
QUIT;
