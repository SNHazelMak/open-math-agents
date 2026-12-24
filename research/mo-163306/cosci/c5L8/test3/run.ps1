param([Parameter(Mandatory=$true)][string]$Name)
$root=(Resolve-Path (Join-Path $PSScriptRoot '..\..\..')).Path
if ($Name -notmatch '^[A-Za-z0-9_]+$') { throw 'Expected a GAP script stem.' }
& 'C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime\bin\bash.exe' --login -c "cd `$(cygpath -u '$root') && timeout 480 /opt/gap-4.16.1/gap -q -b cosci/c5L8/test3/$Name.g < /dev/null" 2>&1 | Tee-Object (Join-Path $PSScriptRoot "$Name.out")
exit $LASTEXITCODE
