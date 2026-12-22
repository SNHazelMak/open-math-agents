param([ValidateSet('s1','s2','s3','s4','s5','s6')][string[]]$Runs = @('s1','s2','s3','s4','s5','s6'))
$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
$rt = "$env:LOCALAPPDATA\GAP-4.16.1\runtime"
$dir = & "$rt\bin\cygpath.exe" -u $PWD.Path
$checks = @'
  if im[2]<>in_[2] then
    vc[1]:=vc[1]+1;
    if Length(in_[2])>Length(im[2]) and Maximum(in_[2])<Maximum(im[2]) then vc[6]:=vc[6]+1; fi;
  elif im[3]<>in_[3] then vc[2]:=vc[2]+1;
  elif List(LowerCentralSeries(M),Size)<>List(LowerCentralSeries(N),Size) then
    vc[3]:=vc[3]+1;
    Print("LCS ",tag," M ",im," ",List(LowerCentralSeries(M),Size)," N ",in_," ",List(LowerCentralSeries(N),Size),"\n");
  else Error("unexplained pair ",tag); fi;
  ss:=GroupHomomorphismByImages(P,P,[pa,pb,pu],[pb,(pa*pb)^-1,pu*MappedWord(R10WU,[fa,fb,fu],[pa,pb,pu])]);
  if ss=fail or not IsBijective(ss) then Error("final symmetry ",tag); fi;
  vc[4]:=vc[4]+1;
  sc := EvMatch(im, in_);
'@
foreach ($name in $Runs) {
    $src = Get-Content .\sym_search.g -Raw
    # The early logs have neither the twist index nor a sixth random pool draw.
    if ($name -in 's1','s2') {
        $src = $src.Replace('Random([2..6])','Random([2..5])').Replace('R10WU := Random(WUL);','R10WU := One(F);')
        $src = $src.Replace('cls, Position(WUL, R10WU)','cls')
    }
    $src = $src -replace '(?m)^    PrintTo\(Concatenation\("cand_.*$',''
    if ($src.Contains('PrintTo(')) { throw 'Unexpected write in search driver' }
    $src = $src.Replace('im, in_, sc;','im, in_, sc, ss;').Replace('  sc := EvMatch(im, in_);',$checks)
    $src = $src.Replace('sQ := GroupHomomorphismByImages(Q, Q','vc[5]:=vc[5]+1; sQ := GroupHomomorphismByImages(Q, Q')
    $driver = Get-Content ".\$name.g" -Raw
    $code = "WUI:=[1];; vc:=[0,0,0,0,0,0];;`n" + $driver.Replace('Read("sym_search.g");;', $src + "`n" + 'Print("COUNTS ",vc,"\n");;')
    $out = $code | & "$rt\bin\bash.exe" --login -c "cd '$dir' && /opt/gap-4.16.1/gap -q -b -o 6g 2>&1"
    $original = Get-Content ".\$name.out"
    $pattern = '^(Q |DONE|R10best|FULLCHEAP|nosigma|WITNESS)'
    if (($out -match '^Error') -or !(($out -match '^COUNTS ')) -or
        (($out -match $pattern) -join "`n") -cne (($original -match $pattern) -join "`n")) {
        $out | Select-Object -Last 8
        throw "$name replay mismatch"
    }
    "$name trace matched: [ ab, centre, lower central, final automorphisms, parent checks, higher rank AND lower exponent ]"
    $out -match '^(LCS |COUNTS )'
}
