param([string]$Cand,[int]$T=900)
Set-Location $PSScriptRoot
New-Item -ItemType Directory -Force vrf2_ev | Out-Null
Copy-Item ..\..\evolve\evaluate.ps1,..\..\evolve\evaluate.g -Destination vrf2_ev -Force
$r = & pwsh -File vrf2_ev\evaluate.ps1 $Cand $T
$r | Set-Content -Encoding ascii ("vrf2_" + [IO.Path]::GetFileNameWithoutExtension($Cand) + ".eval")
"$Cand $r"
