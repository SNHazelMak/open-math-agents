Print("hello\n");
CheckD8 := function()
  local D, n;
  D := DihedralGroup(8);
  n := Number(D, x -> x^2 = One(D));
  Print("n=", n, "\n");
end;
CheckD8();
Print("ok\n");
QUIT;
