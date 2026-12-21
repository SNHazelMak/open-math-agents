# Usage: pwsh -File evaluate.ps1 <candidate.g> [timeoutSeconds]
# Prints one JSON line {"score":..,"max":100,"valid":..,"summary":..,"size":..} (score 0 on error/timeout).
param([string]$Cand, [int]$Timeout = 600)
$ErrorActionPreference = 'Stop'
$d = $PSScriptRoot
$rt = "C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime"
$cp = { param($x) & "$rt\bin\cygpath.exe" -u $x }
$candFull = (Resolve-Path $Cand).Path
$tmp = Join-Path $d ("tmp\run_" + [IO.Path]::GetFileNameWithoutExtension($candFull) + "_" + $PID + ".g")
New-Item -ItemType Directory -Force (Join-Path $d "tmp") | Out-Null
Set-Content -Path $tmp -Encoding ascii -Value ("SizeScreen([4000, 24]);;`nRead(`"" + (& $cp "$d\evaluate.g") + "`");;`nRead(`"" + (& $cp $candFull) + "`");;`nEvMain();`nQUIT;")
$out = & "$rt\bin\bash.exe" --login -c ("timeout $Timeout /opt/gap-4.16.1/gap -q -b -o 6g '" + (& $cp $tmp) + "' < /dev/null 2>&1")
Remove-Item $tmp -ErrorAction SilentlyContinue
$line = $out | Where-Object { $_ -like 'EVAL *' } | Select-Object -Last 1
if ($line) { $line.Substring(5) }
else {
  $err = (($out | Select-Object -Last 6) -join ' ').Replace('\', '/').Replace('"', "'")
  "{`"score`":0,`"max`":100,`"valid`":false,`"summary`":`"error or timeout: $err`"}"
}
