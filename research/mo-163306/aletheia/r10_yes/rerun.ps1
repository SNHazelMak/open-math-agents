# draft_2 reproducibility: rerun the UNMODIFIED drivers <name>.g against the versioned sym_search.g,
# writing rerun_<name>.out, then compare the trace lines with the stored <name>.out.
param([string[]]$Names=@('t0','s1','s2','s3','s4','s5','s6','s7'))
$Names = @($Names | % { $_ -split ',' } | ? { $_ })
Set-Location $PSScriptRoot
$rt="$env:LOCALAPPDATA\GAP-4.16.1\runtime"
$dir=& "$rt\bin\cygpath.exe" -u $PWD.Path
$jobs=foreach($n in $Names){ Start-Job -ArgumentList $rt,$dir,$n -ScriptBlock { param($rt,$dir,$n) & "$rt\bin\bash.exe" --login -c "cd '$dir' && timeout 580 /opt/gap-4.16.1/gap -q -b -o 6g '$n.g' < /dev/null > 'rerun_$n.out' 2>&1" } }
$jobs | Wait-Job | Out-Null
$pat='^(Q |DONE|R10best|FULLCHEAP|nosigma|WITNESS)'
foreach($n in $Names){ if(!(Test-Path "$n.out")){ "$n (new run, no stored trace)"; continue }
  $a=((Get-Content "$n.out") -match $pat) -join "`n"; $b=((Get-Content "rerun_$n.out") -match $pat) -join "`n"
  "$n trace identical: $($a -ceq $b)"; (Get-Content "rerun_$n.out") -match '^(COUNTS|FINALSIGMA|Error)' }


