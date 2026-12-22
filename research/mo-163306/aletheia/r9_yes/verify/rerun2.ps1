param([string]$List)
$Names=$List -split ','
$rt='C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime'
$base=Split-Path $PSScriptRoot -Parent
$dir=& "$rt\bin\cygpath.exe" -u $base
foreach($n in $Names){
  & "$rt\bin\bash.exe" --login -c "cd '$dir' && timeout 600 /opt/gap-4.16.1/gap -q -b -o 6g '$n.g' < /dev/null > 'verify/$n.out' 2>&1"
}

