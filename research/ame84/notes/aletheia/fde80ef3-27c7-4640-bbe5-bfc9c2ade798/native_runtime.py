"""Use the published exact sources, but load a newly built DLL in the audit directory."""
import os
from pathlib import Path
import subprocess
import sys

from check_census import EXACT, HERE


def load():
    if not __debug__:
        raise RuntimeError("Run without -O")
    dll = HERE / "torus.dll"
    vswhere = Path(os.environ["ProgramFiles(x86)"]) / "Microsoft Visual Studio" / "Installer" / "vswhere.exe"
    vs = subprocess.check_output([vswhere, "-latest", "-products", "*", "-requires",
                                  "Microsoft.VisualStudio.Component.VC.Tools.x86.x64",
                                  "-property", "installationPath"], text=True).strip()
    cmd = f'call "{vs}\\VC\\Auxiliary\\Build\\vcvars64.bat" >nul && cl /nologo /O2 /EHsc /LD "{EXACT}\\torus.cpp" /link /OUT:torus.dll'
    subprocess.run(cmd, shell=True, cwd=HERE, check=True,
                   env={**os.environ, "TEMP": str(HERE), "TMP": str(HERE)})
    for s in ("obj", "exp", "lib"):
        (HERE / f"torus.{s}").unlink(missing_ok=True)
    assert dll.is_file()
    sys.path.insert(0, str(EXACT))
    import phase
    phase.HERE = HERE
    import solve
    return solve
