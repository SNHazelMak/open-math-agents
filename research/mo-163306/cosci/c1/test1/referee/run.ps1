param([string]$Script, [string]$Out, [int]$Limit=600)
# Run a GAP script (path relative to research\mo-163306) from the problem root; output to $Out.
$rt='C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime'
$root=(Resolve-Path "$PSScriptRoot\..\..\..\..").Path
$croot=& "$rt\bin\cygpath.exe" -u $root
if ($Limit -gt 840) {throw 'Use a shorter job'}
$o = & "$rt\bin\bash.exe" --login -c "cd '$croot' && timeout $Limit /opt/gap-4.16.1/gap -q -b --quitonbreak -o 6g $Script < /dev/null 2>&1"
$o | Set-Content -Encoding ascii $Out
"EXIT $LASTEXITCODE" | Add-Content $Out
