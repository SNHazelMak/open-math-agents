param([string]$Name,[string]$Body)
$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
$rt='C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime'
$dir=& "$rt\bin\cygpath.exe" -u $PWD.Path
Set-Content -Encoding ascii "$Name.g" "SizeScreen([4000,24]);; LoadPackage(`"smallgrp`");; start9:=Runtime();; cap9:=380000;;`n$Body`nQUIT;"
& "$rt\bin\bash.exe" --login -c "cd '$dir' && /opt/gap-4.16.1/gap -q -b '$Name.g' < /dev/null > '$Name.out' 2>&1"
Get-Content "$Name.out" -Tail 3
