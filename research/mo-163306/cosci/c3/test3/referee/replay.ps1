param([string]$Name, [string]$Script, [int]$Seconds = 180)
$bin = "C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime\bin"
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
$prob = Resolve-Path (Join-Path $here "..\..\..\..")
Set-Location $prob
$base = & "$bin\cygpath.exe" -u (Get-Location).Path
$src = & "$bin\cygpath.exe" -u (Resolve-Path $Script).Path
$log = Join-Path $here "$Name.log"
$cmd = "cd '$base' && timeout $Seconds /opt/gap-4.16.1/gap -q -b '$src' < /dev/null"
& "$bin\bash.exe" --login -c $cmd | Tee-Object -FilePath $log
exit $LASTEXITCODE
