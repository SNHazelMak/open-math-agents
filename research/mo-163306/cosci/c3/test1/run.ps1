param([string]$Script="check", [int]$Limit=480)
$rt='C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime'
$root=& "$rt\bin\cygpath.exe" -u (Get-Location).Path
if ($Limit -gt 570) {throw 'Use a shorter job'}
& "$rt\bin\bash.exe" --login -c "cd '$root' && timeout $Limit /opt/gap-4.16.1/gap -q -b --quitonbreak cosci/c3/test1/$Script.g < /dev/null"
exit $LASTEXITCODE
