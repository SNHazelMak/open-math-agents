$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
$env:TMP = $env:TEMP = $PWD.Path
$src = '..\..\..\..\teams\eac9d50a-ca2e-46cc-8cc7-a0aea05ea898\k2-eight\drat-trim.c'
$ref = '..\..\..\aletheia\a212cd40-b55d-46fd-b0db-b5fc386a23cc'
if ((Get-FileHash $src).Hash -ne '199a4927613b25bd2e9a730f7fa3ac255510308b0ee722af191481c360e1cbaa') { throw 'Unexpected checker source' }
$vc = (Get-ChildItem 'C:\Program Files\Microsoft Visual Studio\18\Enterprise\VC\Tools\MSVC' -Directory | Sort-Object Name | Select-Object -Last 1).FullName
$kit = 'C:\Program Files (x86)\Windows Kits\10'
$ver = (Get-ChildItem "$kit\Include" -Directory | Sort-Object Name | Select-Object -Last 1).Name
$env:INCLUDE = "$vc\include;$kit\Include\$ver\ucrt;$kit\Include\$ver\shared;$kit\Include\$ver\um"
$env:LIB = "$vc\lib\x64;$kit\Lib\$ver\ucrt\x64;$kit\Lib\$ver\um\x64"
$stem = 'holes254_gpt63astra_r2'
if ((Test-Path "$stem.obj") -or (Test-Path "$stem.exe")) { throw 'Build target exists' }
try {
    & "$vc\bin\Hostx64\x64\cl.exe" /nologo /std:c17 /O2 /D_CRT_SECURE_NO_WARNINGS /Dgetc_unlocked=_getc_nolock /Dputc_unlocked=_putc_nolock "/I$ref" $src "/Fo:$stem.obj" "/Fe:$stem.exe"
    if ($LASTEXITCODE) { throw 'Checker build failed' }
    & 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe' -B "$stem.py"
    if ($LASTEXITCODE) { throw 'Checker failed' }
} finally {
    Remove-Item "$stem.obj","$stem.exe" -ErrorAction SilentlyContinue
}
