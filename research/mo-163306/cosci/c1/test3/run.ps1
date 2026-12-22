param([string]$File="sweep.g", [int]$Seconds=450)
$ErrorActionPreference="Stop"
$rt="C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime\bin"
$base=& "$rt\cygpath.exe" -u (Resolve-Path "$PSScriptRoot\..\..\..").Path
$src=& "$rt\cygpath.exe" -u (Resolve-Path "$PSScriptRoot\$File").Path
& "$rt\bash.exe" --login -c "cd '$base' && timeout $Seconds /opt/gap-4.16.1/gap -q -b '$src' < /dev/null 2>&1"
exit $LASTEXITCODE
