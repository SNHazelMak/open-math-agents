param([string]$Name, [string]$Code)
$ErrorActionPreference='Stop'
$bin='C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime\bin'
$file=Join-Path $PSScriptRoot "$Name.g"
$root=(Resolve-Path "$PSScriptRoot\..\..\..").Path
$cwd=& "$bin\cygpath.exe" -u $root
Set-Content $file -Encoding ascii -Value "SizeScreen([4000,24]);;`nRead(`"cosci/c5L8/test1/ff.g`");;`n$Code`nQUIT;"
$u=& "$bin\cygpath.exe" -u $file
& "$bin\bash.exe" --login -c "cd '$cwd' && timeout 565 /opt/gap-4.16.1/gap -q -b '$u' < /dev/null 2>&1" | Tee-Object -FilePath "$PSScriptRoot\$Name.out"
