param([string]$label)
Add-Type -Path .\Lp5c_clique.cs
$base=(Get-Location).Path+"\Lp5c_check"+$label
[Lp5cClique]::new().Run("$base.out","$base.clique")
Get-Content "$base.clique"
