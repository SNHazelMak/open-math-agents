param([string] $Source = 'enumerate.cpp')
$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
$env:TMP = $env:TEMP = $PWD.Path
$vc = (Get-ChildItem 'C:\Program Files\Microsoft Visual Studio\18\Enterprise\VC\Tools\MSVC' -Directory | Select-Object -Last 1).FullName
$sdk = 'C:\Program Files (x86)\Windows Kits\10'
$version = (Get-ChildItem "$sdk\Include" -Directory | Select-Object -Last 1).Name
$env:INCLUDE="$vc\include;$sdk\Include\$version\ucrt;$sdk\Include\$version\shared;$sdk\Include\$version\um"
$env:LIB="$vc\lib\x64;$sdk\Lib\$version\ucrt\x64;$sdk\Lib\$version\um\x64"
& "$vc\bin\Hostx64\x64\cl.exe" /nologo /std:c++17 /EHsc /O2 /openmp $Source
if ($LASTEXITCODE) { throw 'Build failed' }
