param([string]$Python = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe')
$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
foreach ($part in 'enumerate','moments','filter','quadratic','graph','cubic') {
    if ($part -eq 'filter') {
        & $Python -B filter.py | Tee-Object filter.out
    } else {
        .\build.ps1 "$part.cpp"
        & ".\$part.exe" | Tee-Object "$part.out"
    }
    if ($LASTEXITCODE) { throw "Error running $part" }
}
foreach ($rank in 0..4) {
    $inputPath = if ($rank -eq 4) { 'unresolved4.bin' } else { "long$rank.bin" }
    & $Python -B filter.py $rank $inputPath | Set-Content "unresolved$rank.jsonl" -Encoding ascii
    if ($LASTEXITCODE) { throw "Error exporting rank $rank" }
}
& $Python -B audit.py | Tee-Object audit.out
if ($LASTEXITCODE) { throw "Error in independent checks" }
