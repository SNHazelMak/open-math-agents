param([string]$Job)
$ErrorActionPreference="Stop"
Set-Location "$PSScriptRoot\..\..\.."
$bash="C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime\bin\bash.exe"
$base="cosci/c4/test3/$Job"
& $bash --login -c "cd `"`$(cygpath -u '$($PWD.Path)')`" && timeout 540 /opt/gap-4.16.1/gap -q -b $base.g < /dev/null > $base.out 2>&1"
Get-Content "cosci\c4\test3\$Job.out" -Tail 20
