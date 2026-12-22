LoadPackage("io");;
FAMIDS := [];;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r7_yes/moved2_128b.g");
RunTO := function(ids)
  local id, r;
  for id in ids do
    r := IO_CallWithTimeout(rec(seconds := 45), function() FAMIDS := [id]; Run(); return true; end);
    if r[1] = false then Print("TIMEOUT ", id, "\n"); fi;
  od;
end;;
RunTO([1617,1618,1602,1390,1639,1640,1755,1756,1759,1760,2140,2142,2169,1608,1613,1616,1620,1621,1622,1623,1631,1633,1634,1646,1648,1690,1714,1757,1758,2137,2138,2139,2141,2153,2154,2156,2158,2159,2160,2162,2164,2165,2166,2168,2176,2197]);
Print("ALLDONE\n");
QUIT;

