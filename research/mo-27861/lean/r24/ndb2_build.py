from pathlib import Path
from ndb_build import defs

def read(name):
    return Path(name + ".lean").read_text(encoding="utf-8")

def part(s, a, b):
    return "\n".join(s.splitlines()[a-1:b]) + "\n"

# Local growth from attempt B1, hypercentral / cutoff arguments from C1.
c = read("NdC_a1")
orbit = read("ndb_orbit")
orbit = (part(orbit, 1, 128) + part(orbit,147,148)).replace(
    "section Orbit", "section Orbit\nvariable {R : Type} [Group R]").replace(
    "(C D : Cover Q)", "(C : Cover Q) (D : Cover R)").replace(
    "{C D : Cover Q}", "{C : Cover Q} {D : Cover R}").replace(
    "l : MulAut Q", "l : Q ≃* R").replace("l⁻¹ q", "l.symm q").replace(
    "hgq, MulAut.apply_inv_self", "hgq, MulEquiv.apply_symm_apply").replace(
    "over `Q` up to a twist by an automorphism of `Q`", "allowing an isomorphism of bases")
pre = (part(c,36,46) + part(c,54,390) + part(c,709,767) + part(c,929,936)).replace(
    "namespace NdC", "namespace NonDirect.Tower\nopen NonDirect")
post = (part(c,676,708) + part(c,768,928) + part(c,937,1019)).replace("NdC","NonDirect.Tower")
all_parts = ["import Mathlib", defs(), read("ndb_step"), read("ndb_grow"), orbit,
             pre, read("ndb2_fibre"), read("ndb2_score"), post, "end MO27861Skel"]
out = "\n\n".join(s.strip() for s in all_parts)
Path("NdB_a2.lean").write_text("\n".join(x.rstrip() for x in out.splitlines()) + "\n",
                               encoding="utf-8", newline="\n")
