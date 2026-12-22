# Rescore every population entry with the current evaluator (parallel), then rewrite population.json.
param([int]$Parallel = 6)
$d = $PSScriptRoot
$pop = Get-Content "$d\population.json" -Raw | ConvertFrom-Json
$jobs = @()
foreach ($e in $pop) {
  while (@($jobs | Where-Object { $_.State -eq 'Running' }).Count -ge $Parallel) { Start-Sleep 5 }
  $jobs += Start-Job -ArgumentList $d, $e.path, $e.cid -ScriptBlock {
    param($d, $path, $cid)
    $r = & pwsh -NoProfile -File "$d\evaluate.ps1" $path 600
    [pscustomobject]@{ cid = $cid; out = ($r | Select-Object -Last 1) }
  }
}
$res = $jobs | Wait-Job | Receive-Job
foreach ($e in $pop) {
  $o = ($res | Where-Object { $_.cid -eq $e.cid } | Select-Object -First 1).out
  try { $j = $o | ConvertFrom-Json } catch { $j = $null }
  if ($j) { $e.score = [double]$j.score; $e.valid = $j.valid; $e.summary = "[rescored Case2] " + $j.summary }
  else { $e.score = 0; $e.summary = "[rescore failed] $o" }
}
$pop | ConvertTo-Json -Depth 5 | Set-Content -Encoding utf8 "$d\population.json"
$pop | Sort-Object score -Descending | Select-Object -First 12 | ForEach-Object { "{0,-10} {1,6} {2}" -f $_.cid, $_.score, $_.summary }
