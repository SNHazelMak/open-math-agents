$dir=(Get-Location).Path
Add-Type -Path .\Lp5c_filter.cs
[Lp5c]::new().Run("$env:LOCALAPPDATA\GAP-4.16.1\runtime\opt\gap-4.16.1\pkg\smallgrp\small7",$dir)
Get-Content .\Lp5c_filter.out -Tail 1
