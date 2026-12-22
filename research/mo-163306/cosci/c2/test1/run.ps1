param([string]$g,[string]$out,[int]$t=840)
$root = (Resolve-Path "$PSScriptRoot\..\..\..").Path
$bash = "C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime\bin\bash.exe"
$r = & $bash --login -c "cygpath -u '$root'"
& $bash --login -c "cd '$r' && timeout $t /opt/gap-4.16.1/gap -q -b -o 6g cosci/c2/test1/$g < /dev/null > cosci/c2/test1/$out 2>&1"
