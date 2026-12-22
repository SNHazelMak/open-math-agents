param([string]$Name)
$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
# Use the repository evaluator verbatim in a local copy so that its generated
# input driver stays within the output directory.
$evaluator = '..\..\evolve'
Copy-Item "$evaluator\evaluate.ps1","$evaluator\evaluate.g" -Destination .
try {
    & .\evaluate.ps1 "$Name.g" 480 | Tee-Object -FilePath "$Name.eval"
} finally {
    Remove-Item .\evaluate.ps1,.\evaluate.g
}
