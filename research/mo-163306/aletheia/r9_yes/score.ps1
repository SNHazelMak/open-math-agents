param([string]$Name)
$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
# The original evaluator writes its driver beside the script. Keep that
# write and the evaluator copies inside r9_yes.
New-Item -Force -ItemType Directory -Path evolve | Out-Null
Copy-Item ..\..\evolve\evaluate.g,..\..\evolve\evaluate.ps1 -Destination evolve
try {
    pwsh -File evolve\evaluate.ps1 "$Name.g" 900 | Tee-Object -FilePath "$Name.eval"
} finally {
    Remove-Item evolve\evaluate.g,evolve\evaluate.ps1
}
