param([string]$Script,[int]$T=600)
Set-Location $PSScriptRoot
$rt = 'C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime'
$dir = & "$rt\bin\cygpath.exe" -u $PWD.Path
$o = "vrf2_" + [IO.Path]::GetFileNameWithoutExtension($Script) + ".out"
& "$rt\bin\bash.exe" --login -c "cd '$dir' && timeout $T /opt/gap-4.16.1/gap -q -b -o 6g '$Script' < /dev/null > '$o' 2>&1"
"DONE $Script"
