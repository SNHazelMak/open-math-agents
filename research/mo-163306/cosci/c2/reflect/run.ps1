param([string]$G, [int]$T = 840)
$rt = "C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime"
$root = "C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-urban-umbrella\research\mo-163306"
$gf = (Resolve-Path $G).Path
$out = [IO.Path]::ChangeExtension($gf, ".out")
$cg = & "$rt\bin\cygpath.exe" -u $gf
$cr = & "$rt\bin\cygpath.exe" -u $root
& "$rt\bin\bash.exe" --login -c "cd '$cr' && timeout $T /opt/gap-4.16.1/gap -q -b -o 8g '$cg' < /dev/null 2>&1" | Tee-Object -FilePath $out
