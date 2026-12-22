$ErrorActionPreference = "Stop"
Set-Location $PSScriptRoot
$env:TMP = $env:TEMP = $PWD.Path
$vc = (Get-ChildItem 'C:\Program Files\Microsoft Visual Studio\18\Enterprise\VC\Tools\MSVC' -Directory | Sort-Object Name | Select-Object -Last 1).FullName
$sdk = 'C:\Program Files (x86)\Windows Kits\10'
$ver = (Get-ChildItem "$sdk\Include" -Directory | Sort-Object Name | Select-Object -Last 1).Name
$env:INCLUDE="$vc\include;$sdk\Include\$ver\ucrt;$sdk\Include\$ver\shared;$sdk\Include\$ver\um"
$env:LIB="$vc\lib\x64;$sdk\Lib\$ver\ucrt\x64;$sdk\Lib\$ver\um\x64"
$src = '..\..\..\teams\60b1db30-7300-47e5-9b2c-e8fcac54d355\k2-close'
$cl = "$vc\bin\Hostx64\x64\cl.exe"
& $cl /nologo /O2 /std:c++17 /EHsc audit.cpp
if ($LASTEXITCODE) {throw "audit build failed"}
& $cl /nologo /O2 /std:c17 /D_CRT_SECURE_NO_WARNINGS /Dgetc_unlocked=_getc_nolock /Dputc_unlocked=_putc_nolock "/I$src" "$src\drat-trim.c" /Fe:drat-trim.exe
if ($LASTEXITCODE) {throw "checker build failed"}
