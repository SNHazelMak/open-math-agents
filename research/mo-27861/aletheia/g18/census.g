SizeScreen([300,50]);;
CensusOrders:=function(n)
  local d,a,file,f,t,r,i;
  d:=Directory("../../search/out"); a:=[];
  for file in DirectoryContents(d) do
    if StartsWith(file,Concatenation("ag_",String(n),"_")) and EndsWith(file,".txt") then
      f:=InputTextFile(Filename(d,file));
      while not IsEndOfStream(f) do
        t:=ReadLine(f);
        if t=fail then break; fi;
        r:=SplitString(t," \r\n"); i:=Int(r[2]);
        if Int(r[1])<>n or IsBound(a[i]) then Error("census"); fi;
        a[i]:=Int(r[4]);
      od;
      CloseStream(f);
    fi;
  od;
  if Length(a)<>NrSmallGroups(n) or not IsDenseList(a) then Error("census incomplete"); fi;
  return a;
end;;
