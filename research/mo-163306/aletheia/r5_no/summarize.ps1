param([string]$File = "line_probe.out")
$lines = Get-Content $File
$cand = ""
$res = @()
for ($i = 0; $i -lt $lines.Count; $i++) {
  if ($lines[$i] -like "=== *") { $cand = ($lines[$i] -split " ")[1] }
  if ($lines[$i] -like "-- N found*") {
    if ($i + 9 -ge $lines.Count) { break }
    $g = @(); $m = @()
    foreach ($k in 0..2) {
      $g += ($lines[$i + 1 + 3 * $k] -replace "^ line \d: ", "")
      $m += $lines[$i + 2 + 3 * $k]
    }
    $odd = -1
    foreach ($k in 0..2) {
      $o = @(0..2 | Where-Object { $_ -ne $k })
      if ($g[$o[0]] -eq $g[$o[1]] -and $g[$k] -ne $g[$o[0]]) { $odd = $k }
    }
    # predicate pattern per line: which "X?true/false" flags hold
    $flags = @()
    foreach ($k in 0..2) {
      $flags += ,([regex]::Matches($m[$k], "(\S+)\?(true|false)") | ForEach-Object { $_.Groups[1].Value + "=" + $_.Groups[2].Value })
    }
    $sel = @()
    if ($odd -ge 0) {
      $names = [regex]::Matches($m[0], "(\S+)\?(true|false)") | ForEach-Object { $_.Groups[1].Value }
      foreach ($n in $names) {
        $vals = 0..2 | ForEach-Object { ($flags[$_] | Where-Object { $_ -like "$n=*" }) -replace ".*=", "" }
        $o = @(0..2 | Where-Object { $_ -ne $odd })
        if ($vals[$o[0]] -eq $vals[$o[1]] -and $vals[$odd] -ne $vals[$o[0]]) { $sel += "$n(odd=$($vals[$odd]))" }
      }
    }
    $res += [pscustomobject]@{cand = $cand; head = $lines[$i].Substring(13); odd = $odd + 1; selectors = ($sel -join " ") }
  }
}
$res | Group-Object cand, head, odd, selectors | ForEach-Object { "{0,4} x {1}" -f $_.Count, $_.Name }
