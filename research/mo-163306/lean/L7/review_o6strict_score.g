SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Independent reviewer screen: scores over ALL subgroups of the action quotient.
# sigma^r = |J|^(r+1) / idx^r  (epsilon = 1/r)
cnt:=[0,0,0,0,0];;
for o in [16,32,64] do
  for id in [1..NumberSmallGroups(o)] do
    if o=64 and id mod 13<>3 then continue; fi;
    g:=SmallGroup(o,id); if IsAbelian(g) then continue; fi;
    for b in Filtered(NormalSubgroups(g),IsAbelian) do
      c:=Centralizer(g,b); if Index(g,c)<4 then continue; fi;
      hom:=NaturalHomomorphismByNormalSubgroup(g,c); q:=Image(hom);
      subs:=List(ConjugacyClassesSubgroups(q),x->Elements(x));; subs:=Concatenation(subs);;
      fx:=List(subs,s->Size(Centralizer(b,PreImage(hom,s))));
      tightok:=ForAll([1..Length(subs)],i->Size(subs[i])=1 or Size(b)/fx[i]>=2*Size(subs[i]));
      for r in [1,2,3] do
        sc:=List([1..Length(subs)],i->Size(subs[i])^(r+1)*fx[i]^r);  # proportional to sigma^r
        m:=Maximum(sc);
        mx:=Filtered([1..Length(subs)],i->sc[i]=m);
        top:=subs[mx[1]];
        for i in mx do top:=ClosureGroup(top,subs[i]); od;
        if sc[Position(subs,top)]<>m then Error("join of maximizers"); fi;
        for i in mx do for k in mx do
          if sc[Position(subs,Intersection(subs[i],subs[k]))]<>m then Error("meet"); fi;
        od; od;
        cnt[1]:=cnt[1]+1;
        # restricted maximizers in each subgroup contained in global top
        for s0 in Filtered(subs,x->Index(q,x)=2) do
          ii:=Filtered([1..Length(subs)],i->IsSubgroup(s0,subs[i]));
          m0:=Maximum(sc{ii}); t0:=TrivialSubgroup(q);
          for i in ii do if sc[i]=m0 then t0:=ClosureGroup(t0,subs[i]); fi; od;
          if not IsSubgroup(top,t0) then Error("restricted"); fi;
          cnt[2]:=cnt[2]+1;
        od;
        if tightok then
          for i in [1..Length(subs)] do
            if Size(subs[i])>1 and Size(b)/fx[i]=2*Size(subs[i]) and Size(subs[i])>=2^r then
              if not IsSubgroup(top,subs[i]) then Error("tight absorption"); fi;
              cnt[3]:=cnt[3]+1;
            fi;
          od;
          # tight join with nontrivial intersection
          for i in [1..Length(subs)] do for k in [1..Length(subs)] do
            if Size(subs[i])>1 and Size(subs[k])>1 and Size(b)/fx[i]=2*Size(subs[i]) and Size(b)/fx[k]=2*Size(subs[k])
               and Size(Intersection(subs[i],subs[k]))>1 then
              jn:=ClosureGroup(subs[i],subs[k]);
              if Size(b)/Size(Centralizer(b,PreImage(hom,jn)))<>2*Size(jn) then Error("tight join"); fi;
              cnt[4]:=cnt[4]+1;
            fi;
          od; od;
        fi;
        if top<>q and Size(top)>1 then cnt[5]:=cnt[5]+1; fi;
      od;
    od;
  od;
od;
Print("review screen [maximizer checks, restricted, tight absorptions, tight joins, proper nontrivial tops] ",cnt,"\n");
QUIT;
