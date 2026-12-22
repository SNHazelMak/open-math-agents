param([string]$Pre, [string]$Script, [string]$Out, [int]$Secs = 840)
$root = "C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-urban-umbrella\research\mo-163306"
$bash = "C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime\bin\bash.exe"
$ru = & $bash --login -c "cygpath -u '$root'"
$tmp = Join-Path $root ("cosci\c1\reflect\run_" + [IO.Path]::GetFileNameWithoutExtension($Out) + ".g")
Set-Content -Path $tmp -Value ($Pre + "`nRead(`"cosci/c1/reflect/$Script`");`n") -Encoding ascii
$tu = "cosci/c1/reflect/" + (Split-Path $tmp -Leaf)
& $bash --login -c "cd '$ru' && timeout $Secs /opt/gap-4.16.1/gap -q -b $tu < /dev/null > cosci/c1/reflect/$Out 2>&1"
Get-Content (Join-Path $root "cosci\c1\reflect\$Out")
