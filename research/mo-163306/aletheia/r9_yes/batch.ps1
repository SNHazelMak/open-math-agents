param([string]$Name,[string]$Files,[int]$Lo,[int]$Hi,[int]$Cap=115000,[int]$MaxSize=0,[int]$MinSize=0)
$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
$ids=foreach ($line in (Get-Content ($Files.Split(',')))) {
    if ($line -match '^BASE (\d+) (\d+) ' -and [int]$Matches[1] -ge $Lo -and [int]$Matches[1] -le $Hi -and
        ($MaxSize -eq 0 -or [long]$Matches[2] -le $MaxSize) -and [long]$Matches[2] -gt $MinSize) {
        [int]$Matches[1]
    }
}
$ids=$ids | Sort-Object -Unique
& .\run.ps1 $Name ('Read("screen.g");; cap9:='+$Cap+';; Batch9(['+($ids -join ',')+']);')
