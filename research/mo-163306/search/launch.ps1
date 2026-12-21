# Generate resumable striped GAP job files and print their cygwin paths.
# Usage: launch.ps1 -N 9 -Workers 10 -Block 10000 -Mode triple|pair
# Each worker processes blocks [s, s+Block-1] not yet marked DONE/PDONE in out\<mode>_<N>_w*.txt.
# Run the jobs with run_jobs.sh from one attached bash (Start-Process + cygwin --login is unreliable here).
param([int]$N, [int]$Workers, [int]$Block, [string]$Mode = 'triple')
$d = $PSScriptRoot
$rt = "C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime"
$total = @{5=51; 6=267; 7=2328; 8=56092; 9=10494213}[$N]
$tag = if ($Mode -eq 'pair') { 'PDONE' } else { 'DONE' }
$fn = if ($Mode -eq 'pair') { 'MOPairRange' } else { 'MORange' }
$done = @{}
Get-ChildItem "$d\out\${Mode}_${N}_w*.txt" -ErrorAction SilentlyContinue | ForEach-Object {
  Select-String $_.FullName -Pattern "^$tag $N (\d+) " | ForEach-Object { $done[[int]$_.Matches[0].Groups[1].Value] = 1 }
}
$starts = @(); for ($s = 1; $s -le $total; $s += $Block) { if (-not $done.ContainsKey($s)) { $starts += $s } }
$sg = & "$rt\bin\cygpath.exe" -u "$d\search.g"
$od = & "$rt\bin\cygpath.exe" -u "$d\out"
for ($k = 0; $k -lt $Workers; $k++) {
  $mine = @(); for ($j = $k; $j -lt $starts.Count; $j += $Workers) { $mine += $starts[$j] }
  if ($mine.Count -eq 0) { continue }
  $code = "for s in [" + ($mine -join ',') + "] do $fn($N, s, Minimum(s+$Block-1, $total), `"$od/${Mode}_${N}_w$k.txt`"); od;"
  $gfile = "$d\out\job_${Mode}_${N}_w$k.g"
  Set-Content -Path $gfile -Value ("Read(`"$sg`");;`n" + $code + "`nQUIT;") -Encoding ascii
}
