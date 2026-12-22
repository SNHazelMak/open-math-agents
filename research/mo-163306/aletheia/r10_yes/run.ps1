param([string]$Name,[string]$Pre,[string]$Script='sym_search.g')
$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
$rt='C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime'
$dir=& "$rt\bin\cygpath.exe" -u $PWD.Path
Set-Content -Encoding ascii "$Name.g" "SizeScreen([4000,24]);; LoadPackage(`"smallgrp`");;`n$Pre`nRead(`"$Script`");;`nQUIT;"
& "$rt\bin\bash.exe" --login -c "cd '$dir' && timeout 560 /opt/gap-4.16.1/gap -q -b -o 6g '$Name.g' < /dev/null > '$Name.out' 2>&1"
Get-Content "$Name.out" -Tail 8
