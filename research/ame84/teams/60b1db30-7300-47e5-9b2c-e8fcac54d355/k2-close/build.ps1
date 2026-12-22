$env:TEMP=$PWD.Path
$env:TMP=$PWD.Path
$vc=(Get-ChildItem 'C:\Program Files\Microsoft Visual Studio\18\Enterprise\VC\Tools\MSVC' -Directory | Select-Object -Last 1).FullName
$kit='C:\Program Files (x86)\Windows Kits\10'
$ver=(Get-ChildItem "$kit\Include" -Directory | Select-Object -Last 1).Name
$env:INCLUDE="$vc\include;$kit\Include\$ver\ucrt;$kit\Include\$ver\shared;$kit\Include\$ver\um"
$env:LIB="$vc\lib\x64;$kit\Lib\$ver\ucrt\x64;$kit\Lib\$ver\um\x64"
& "$vc\bin\Hostx64\x64\cl.exe" /nologo /std:c17 /O2 /I. /LD /D_CRT_SECURE_NO_WARNINGS checker.c filters.c /Fe:k2proof.dll
if ($LASTEXITCODE) { throw "Checker build failed" }
