param([string]$Name,[string]$Files,[int]$Skip=0,[int]$Count=180,[int]$MinStage=8,[int]$Cap=110000,[switch]$Late,[switch]$Ordinary)
$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
$rows=foreach($line in (Get-Content ($Files.Split(',')))) {
    if($line -match '^(ROW|TWIST) (\d+) (\d+) (?:(\d+) )?\[.*\] (\[ \[.*\])$') {
        $step=[int]$Matches[3]
        $ui=0
        if($Matches[1] -eq 'TWIST') { if ($Ordinary) { continue }; $ui=[int]$Matches[4]; $step+=6 }
        if($step -ge $MinStage) { '['+$Matches[2]+','+$ui+','+$Matches[5]+']' }
    }
}
$rows=$rows | Select-Object -Skip $Skip -First $Count
$fn=if ($Late) {'Late'} else {'Post'}
& .\run.ps1 $Name ('Read("'+$fn.ToLower()+'.g");; cap9:='+$Cap+';; '+$fn+'9(['+($rows -join ',')+']);')
