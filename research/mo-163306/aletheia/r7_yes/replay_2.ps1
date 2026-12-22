$rt='C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime'
$root=& "$rt\bin\cygpath.exe" -u "$PWD"
$batches=@(
 'run_moved_a,run_moved_b,run_moved_c,run_moved_d,run_moved_e',
 'run_m2_a','run_m2_b','run_m2_c','run_m2_d',
 'run_128_h,run_128_d','run_128_g,run_128_c','run_128_e,run_128_a',
 'run_128_b,run_128_f','run_128_i,run_128_l','run_128_j,run_128_k',
 'run_m2_128_a,run_m2_128_b','run_m2_128_c',
 'moved,moved2','moved128,moved128b,moved2_128,moved2_128b'
)
$batches | ForEach-Object -ThrottleLimit 4 -Parallel {
  $rt=$using:rt; $root=$using:root
  $files=$_.Split(',')
  $inputG='LoadPackage("io");; SizeScreen([4000,24]);; Start2:=IO_gettimeofday().tv_sec;; Over2:=function() return IO_gettimeofday().tv_sec-Start2>325; end;;'
  foreach($name in $files){
    $g=Get-Content "$name.g" -Raw
    for($i=0;$i -lt 2;$i++){
      if($g -match '(?m)^Read\("[^"]+/([^"/]+\.g)"\);'){
        $g=$g.Replace($Matches[0],(Get-Content $Matches[1] -Raw))
      }
    }
    $g=$g.Replace('QUIT;','').Replace('for id in FAMIDS do','for id in FAMIDS do if Over2() then Print("BOUNDED\n"); return; fi;').Replace('for d in dl do','for d in dl do if Over2() then Print("BOUNDED\n"); return; fi;').Replace('for z in zcl do','for z in zcl do if Over2() then Print("BOUNDED\n"); return; fi;')
    $g=$g -replace 'r := IO_CallWithTimeout\([^\n]+','if Over2() then Print("BOUNDED\n"); return; fi; FAMIDS:=[id]; Run(); r:=[true];'
    $inputG+="`nPrint(`"BEGIN $name\n`");; if IsBound(FAMIDS) then Unbind(FAMIDS); fi; if IsBound(FAMORD) then Unbind(FAMORD); fi; if IsBound(AUTCAP) then Unbind(AUTCAP); fi;`n"
    if($name -in 'moved','moved2'){$inputG+="FAMIDS:=[197];;`n"}
    if($name -like 'moved*128*'){$inputG+="FAMIDS:=[1617];;`n"}
    $inputG+=$g+"`nPrint(`"END $name\n`");;`n"
  }
  $inputG | & "$rt\bin\bash.exe" --login -c "cd '$root'; /opt/gap-4.16.1/gap -q -b -T -o 3g 2>&1" | Set-Content "rev2_$($files[0]).log"
  $raw=Get-Content "rev2_$($files[0]).log"
  "$($files -join ','): $(($raw -match '^BEGIN|^END|^BOUNDED|^Error|^Syntax error') -join ' '); SEP=$(($raw -match '^SEP').Count)"
}
