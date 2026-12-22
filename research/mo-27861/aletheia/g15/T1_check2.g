# Check the final elimination independently, starting with centre and twist
# partitions rather than the proof's reduced r,d,v table. All parts are logs.
SizeScreen([200,40]);;
T1Numerical := function()
  local n,z,r,e,A,a,ell,delta,g,d,sh,t,v,h,q,il,iu,rows,tests,relaxed;
  rows:=[]; tests:=0; relaxed:=0;
  for n in [4..16] do
    for z in Partitions(n) do
      r:=Length(z); e:=Maximum(z);
      if r<2 or e<3 then continue; fi;
      delta:=Length(Set(z{[2..r]}));
      if r=2 then delta:=0; fi;
      for A in Combinations([1..e-1]) do
        if A=[] or Length(A)>=r then continue; fi;
        a:=Maximum(A); g:=0;
        if r=2 then
          if z[2]>a or (z[2]=1 and e<4) then continue; fi;
          if a=1 then g:=1; fi;
        fi;
        ell:=Sum(A,x->Sum(z,y->Minimum(x,y)));
        if n-delta+2*r+ell+g+2>16 then continue; fi;
        for d in [3..16] do
          if n-delta+(d-1)*r+ell+g+2>16 then break; fi;
          for sh in Tuples([1..e],d-1) do
            if sh<>Reversed(SortedList(sh)) then continue; fi;
            t:=n+Sum(sh,x->Sum(z,y->Minimum(x,y)))-delta;
            for v in [2..16-ell-t-g] do
              q:=ell+t+g+v;
              if Maximum(sh)=e then Error("short generator truncated"); fi;
              il:=q-n;
              AddSet(rows,[r,d,v]);
              for h in [1..v-1] do
                tests:=tests+1;
                iu:=h+Maximum(sh)+Sum(sh)+Sum([h..v-1]);
                if iu>=il then Error("survivor ",[z,A,sh,v,h,q,il,iu]); fi;
                if iu+1>=il then relaxed:=relaxed+1; fi;
              od;
            od;
          od;
        od;
      od;
    od;
  od;
  Print("rows contributing tests ",rows,"\n");
  Print("parameter comparisons=",tests,"; survivors=0; survivors if upper estimate grows by one bit=",relaxed,"\n");
  if tests=0 then Error("empty enumeration"); fi;
end;;
T1Numerical();
Print("T1 CHECK2 PASS\n");
QUIT;
