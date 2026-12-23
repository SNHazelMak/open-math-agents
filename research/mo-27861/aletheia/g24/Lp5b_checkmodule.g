Read("../screenlib.g");;
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;
Mod5b:=function(p,n)
  local k,I,O,U,A,B,As,Bs,t,r,extensions,v,e,f,g,i,j,Y,eval,eq,ds,free,counts,lines,Z,blk;
  k:=GF(p); I:=IdentityMat(n,k); O:=0*I;
  U:=Filtered(Elements(SylowSubgroup(GL(n,p),p)),x->x^p=I);
  counts:=[0,0,0,0];
  extensions:=Set(Cartesian([0..p-1],[0..p-1],[0..p-1]));
  lines:=Concatenation([[0,1]],List([0..p-1],i->[1,i]));
  blk:=function(X,Y,Z)
    return List([1..n],t->Concatenation(X[t],Y[t],Z[t]));
  end;
  for A in U do for B in U do
    if A*B<>B*A then continue; fi;
    r:=n-RankMat(Concatenation(A-I,B-I));
    As:=List([0..p],i->Sum(Concatenation([O],List([1..i],j->A^(j-1)))));
    Bs:=List([0..p],i->Sum(Concatenation([O],List([1..i],j->B^(j-1)))));
    for v in extensions do
      e:=v[1]; f:=v[2]; g:=v[3];
      eq:=Concatenation(blk(As[p+1],O,-e*I),blk(O,Bs[p+1],-f*I),
          blk(I-B,A-I,-g*I),blk(O,O,A-I),blk(O,O,B-I));
      ds:=3*n-RankMat(eq); counts[1]:=counts[1]+1;
      if ds<n then ScreenFail("dimension drop"); fi;
      if ds=n then counts[2]:=counts[2]+1; fi;
      for t in lines do
        i:=t[1]; j:=t[2];
        if (i*e+j*f-Binomial(p,2)*i*j*g) mod p<>0 then continue; fi;
        Y:=A^i*B^j; free:=(p*RankMat((Y-I)^(p-1))=n);
        if ds=n then
          counts[3]:=counts[3]+1;
          if not free then ScreenFail("not free"); fi;
          eval:=blk(As[i+1],A^i*Bs[j+1],O);
          Z:=Concatenation(eq,(A-I)*eval,(B-I)*eval);
          if 3*n-RankMat(Z)<>n/p+r then ScreenFail("successor fixed rank"); fi;
        elif not free then counts[4]:=counts[4]+1; fi;
      od;
    od;
  od; od;
  Print("[p,n]=",[p,n]," [tests,equality,free lines,nonfree lines off equality] ",counts,"\n");
end;;
Mod5b(2,2);
Mod5b(2,3);
Mod5b(2,4);
Mod5b(3,3);
ScreenPass();
