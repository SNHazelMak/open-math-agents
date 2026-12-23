Read("../screenlib.g");;
ScreenSelfTest();;
SizeScreen([2000,1000]);;
L2scan := function(lo,hi)
  local i,H,a,P,Z,A,B,db,na,ng,st,E,v,w,n,j,good;
  na:=0; ng:=0; db:=[]; good:=[];
  for i in [lo..hi] do
    H:=SmallGroup(512,i);
    a:=Size(AutomorphismGroup(H));
    if a in [1024,2048,4096,8192] then
      na:=na+1;
      P:=AutSucc(H);
      Z:=AbelianInvariants(Centre(P));
      E:=Maximum(Z);
      n:=Size(P);
      if E>2 and (Length(Z)>1 or NilpotencyClassOfGroup(P)>2) then
        ng:=ng+1;
        A:=AutomorphismGroup(P);
        v:=Size(A);
        w:=Exponent(Centre(A));
        j:=LogInt(v,2)-LogInt(n,2);
        if not IsPGroup(A) then j:=100; fi;
        st:=[i,n,Z,NilpotencyClassOfGroup(P),v,w,j];
        Print("ROW ",st,"\n");
        Add(db,[n,j]);
        if w=E and j<100 and n>=4096 then
          Add(good,[n,j]);
          Print("KEEP ",st," ",CodePcGroup(P),"\n");
        fi;
        if v<=n then
          B:=AutSucc(P);
          Print("HIT ",st," ",CodePcGroup(P)," ",Size(AutomorphismGroup(B)),"\n");
        fi;
      fi;
    fi;
    if i mod 128=0 then Print("PROGRESS ",i," ",na," ",ng," ",Runtime(),"\n"); fi;
  od;
  Print("SUMMARY ",[lo,hi,na,ng]," ",Collected(db)," ",Collected(good),"\n");
end;;
if IsBound(GAPInfo.SystemEnvironment.L2TAIL) then
  L2scan(897,1024);
else
  L2scan(1,896);
fi;
QUIT_GAP(0);
