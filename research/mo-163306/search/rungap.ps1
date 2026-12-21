# Usage: rungap.ps1 -Name job -Code 'GAP code using $SG (search.g path) and $OUT (out dir)'
# Writes a temporary .g file into out/ and runs GAP in batch mode.
param([string]$Name, [string]$Code)
$ErrorActionPreference = 'Stop'
$d = $PSScriptRoot
$rt = "C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime"
New-Item -ItemType Directory -Force "$d\out" | Out-Null
$sg = & "$rt\bin\cygpath.exe" -u "$d\search.g"
$o = & "$rt\bin\cygpath.exe" -u "$d\out"
$dd = & "$rt\bin\cygpath.exe" -u $d
$body = $Code.Replace('$SG', $sg).Replace('$OUT', $o).Replace('$DIR', $dd)
$gfile = "$d\out\job_$Name.g"
Set-Content -Path $gfile -Value "Read(`"$sg`");;`n$body`nQUIT;" -Encoding ascii
$p = & "$rt\bin\cygpath.exe" -u $gfile
& "$rt\bin\bash.exe" --login -c "/opt/gap-4.16.1/gap -q -b -o 8g '$p'"
