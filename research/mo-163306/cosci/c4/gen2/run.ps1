param([string]$file, [int]$secs = 600)
$bash = "C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime\bin\bash.exe"
$full = (Resolve-Path $file).Path
$root = (Resolve-Path "$PSScriptRoot\..\..\..").Path
$u = & $bash --login -c "cygpath -u '$full'"
$r = & $bash --login -c "cygpath -u '$root'"
$out = [IO.Path]::ChangeExtension($full, ".out")
& $bash --login -c "cd '$r' && timeout $secs /opt/gap-4.16.1/gap -q -b -o 8g '$u' < /dev/null" *> $out
Get-Content $out
