param([Parameter(Mandatory)][int]$Number, [int]$CStart=7)
$ErrorActionPreference = 'Stop'
$rt = 'C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime'
$here = & "$rt\bin\cygpath.exe" -u $PSScriptRoot
$eval = & "$rt\bin\cygpath.exe" -u (Resolve-Path "$PSScriptRoot\..\..\..\evolve\evaluate.g").Path
$entry = if ($Number -eq 7) { 'commuting' } else { 'check' }
@"
SizeScreen([4000,24]);;
O1Start := $CStart;;
Read("$here/cand_$Number.g");;
Read("$eval");;
Read("$here/$entry.g");;
QUIT;
"@ | & "$rt\bin\bash.exe" --login -c '/opt/gap-4.16.1/gap -q -b -T'
