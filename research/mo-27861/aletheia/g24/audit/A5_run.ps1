param([string]$label)
$dir = (Get-Location).Path.Replace('\','/').Replace('C:', '/cygdrive/c')
$cmd = 'cd ' + $dir + ' && timeout -s KILL 900 bash -c ''echo Cygwin_PID=$$; exec /opt/gap-4.16.1/gap -q -b -o 8g A5_' + $label + '.g'' < /dev/null > A5_' + $label + '.out 2>&1'
& "$env:LOCALAPPDATA\GAP-4.16.1\runtime\bin\bash.exe" --login -c $cmd
Get-Content "A5_$label.out" -Tail 30
