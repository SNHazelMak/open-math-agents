Read("../screenlib.g");; ScreenSelfTest();; Read("../g22/Lpg3_ids.g");; Read("Lp5a_lib.g");;
# verbose per-group run for order 128 (partial coverage is recorded line by line)
ids128:=First(LPG3_IDS,b->b[1]=128)[2];;
cnt:=[0,0,0];;
for i in ids128{[1401..2066]} do
  P:=SmallGroup(128,i);
  if not IsAbelian(P) then
    res:=Lp5aTest(P,[128,i]);
    if not res.skip then
      cnt[1]:=cnt[1]+1;
      if res.newstrict then cnt[2]:=cnt[2]+1; fi;
      if res.eq then cnt[3]:=cnt[3]+1; fi;
      Print("OK ",i," a=",res.a," aY>=",res.aY," bound=",res.bound," eq=",res.eq," class=",res.cls,"\n");
    fi;
  fi;
od;
Print("TOTAL128 ",cnt,"\n");
ScreenPass();

