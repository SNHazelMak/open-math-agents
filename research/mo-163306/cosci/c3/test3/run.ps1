param([string]$Script, [int]$Seconds = 180)
$bin = "C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime\bin"
$base = & "$bin\cygpath.exe" -u (Get-Location).Path
$src = & "$bin\cygpath.exe" -u (Resolve-Path "cosci\c3\test3\$Script").Path
& "$bin\bash.exe" --login -c "cd '$base' && timeout $Seconds /opt/gap-4.16.1/gap -q -b '$src' < /dev/null"
