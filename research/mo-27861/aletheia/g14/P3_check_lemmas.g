SizeScreen([220,100]);;
P3Lemmas:=function(p,max)
  local k,n,i,P,D,Z,c,ab,W,v,h,a,d,N,L,T,m,s,stats,g,B,F,w,x,y,pairs,Q,mask,aa,J,j;
  for k in [3..max] do
    n:=p^k;
    stats:=[0,0,0,0,0,0,0];
    for i in [1..NrSmallGroups(n)] do
      P:=SmallGroup(n,i); stats[1]:=stats[1]+1;
      if IsAbelian(P) then continue; fi;
      Z:=Centre(P);
      if n>729 and Size(Z)<p^2 then continue; fi;
      c:=NilpotencyClassOfGroup(P);
      if c<3 then continue; fi;
      stats[2]:=stats[2]+1;
      Q:=P/Z; W:=Reversed(SortedList(AbelianInvariants(Q)));
      ab:=Reversed(SortedList(AbelianInvariants(P)));
      h:=Size(DerivedSubgroup(Q));
      s:=fail;
      if IsCyclic(Z) and Size(Q)=p^5 then
        s:=Size(AutomorphismGroup(P));
        if s mod (2*n)<>0 and s mod (p*n)<>0 then Error("Ban-Zhang-Yu"); fi;
        stats[3]:=stats[3]+1;
      fi;
      if c=3 and h=p and IsCyclic(Z) then
        d:=Length(W);
        N:=(p^d-1)*(p^d-p)/((p^2-1)*(p^2-p));
        L:=Sum([1..d],j->(j-1)*LogInt(W[j],p));
        T:=Size(AutomorphismGroup(AbelianGroup(W)))*Phi(Size(Z))*p^(2-L)/(N*(p^2-1));
        if s=fail then s:=Size(AutomorphismGroup(P)); fi;
        if s<T then Error("class three marking bound"); fi;
        stats[4]:=stats[4]+1;
      fi;
      if c=3 and Length(ab)=2 and ab[2]=p then
        if Maximum(W)>p^2 then Error("one long factor"); fi;
        stats[5]:=stats[5]+1;
      fi;
      if c>=4 and c<=5 and Length(ab)=2 and ab[2]=p and ab[1]>=p^2 then
        D:=DerivedSubgroup(P); F:=FrattiniSubgroup(P); J:=LowerCentralSeries(P);
        g:=MinimalGeneratingSet(P);
        x:=First(g,a->not a^p in D);
        y:=First(AsList(P),a->a^p in D and not a in F);
        if x=fail or y=fail or Size(Group(x,y))<>n then Error("generators"); fi;
        if y^p in J[3] then
          B:=Reversed(UpperCentralSeries(P))[3];
          if not Comm(x^p,y) in J[4] or Exponent(J[4])>p or Exponent(B/Z)>p then Error("gamma bounds"); fi;
          stats[6]:=stats[6]+1;
        else
          if Group(y^p)<>D then Error("metacyclic"); fi;
          if Size(Z)>p then
            aa:=GroupHomomorphismByImages(P,P,[x,y],[x*y,y]);
            if aa=fail or not IsBijective(aa) then Error("metacyclic shift"); fi;
          fi;
          stats[7]:=stats[7]+1;
        fi;
      fi;
    od;
    Print("order ",n," counts ",stats,"\n");
  od;
end;;
P3Lemmas(3,7);
P3Lemmas(5,5);
Print("DONE\n");
QUIT;
