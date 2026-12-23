from pathlib import Path
import re

src=Path('Skeleton.lean').read_text(encoding='utf8')
o1=Path(r'L4c\leaf_O1.lean').read_text(encoding='utf8')
def sect(a,b):
    start=o1.index(a,o1.index('namespace O1\n'))
    return o1[start:o1.index(b,start)]

header="""namespace O5Uniform

open Subgroup L15

variable {w : Witness P} {X Y A T : Subgroup P}

private structure Data (w : Witness P) : Prop where
  full : w.M ⊔ w.N = ⊤
  hb : w.b = 1
  plane : w.HM ⊔ w.N = ⊤
  hs : 2 ≤ w.s
  middle : w.imageN = 2
  md : mass w.D = mass w.M
  nd : mass w.D = mass w.N
  meet : w.HM ⊓ w.D = w.HD
  join : cdK w.M ⊔ w.SD = cdK w.D

-- L15's replacement on both coordinates reduces to the one-sided
-- replacement here: equality of the masses puts K_M inside D.
private theorem setup (full : w.M ⊔ w.N = ⊤) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2) : Data w := by
  have md := mass_D w hb hs plane
  have a := (biggest w.D).extend (show w.D ≤ w.M from inf_le_left) md
  have km : cdK w.M ≤ w.D := a.swap.bottom.trans (biggest w.D).right
  have p := (retract_pair w hs (biggest w.M) (Or.inr plane) (Or.inl km)).1
  have meet : w.HM ⊓ w.D = w.HD :=
    le_antisymm (le_sup_left.trans p.top) (le_inf a.top (biggest _).left)
  have eq : cut w w.HM = w.HD := le_antisymm p.top (meet.ge.trans le_sup_left)
  rw [eq, cut, inf_eq_left.mpr km] at p
  exact ⟨full, hb, plane, hs, middle, md, md.trans (mass_iso w.iso.some), meet,
    le_antisymm ((biggest _).reverse p le_rfl) (p.reverse (biggest _) le_rfl)⟩

private theorem imageOpt (e : w.M ≃* w.N) (md : mass w.D = mass w.M)
    (o : Opt w.D X Y) : Opt w.N (L10.send e X) (L10.send e Y) := by
  have h := send_opt e (o.extend inf_le_left md)
  simp only [send, map_map] at h
  exact h

namespace Data

variable (d : Data w)
include d

private theorem hdN : w.HD ≤ w.HN :=
  ((biggest w.D).extend inf_le_right d.nd).top

private theorem hdM : w.HD ≤ w.HM := d.meet.ge.trans inf_le_left

private theorem kn : cdK w.N ≤ cdK w.D :=
  ((biggest w.D).swap.extend inf_le_right d.nd).bottom

"""
idx=sect('private theorem middle_lt','-- An intermediate optimum').replace('card_cut w.D w.HM','size_inf w.HM w.D').replace('card_cut w.D w.HN','size_inf w.HN w.D').replace('best ', 'biggest ')
cover="""-- L15 gives a labelling of the CD lattice of M (hence N) only two
-- steps longer than D. A proper intermediate optimum would need three.
private theorem cover (o : Opt w.N X Y) : X ≤ w.HD ∨ w.HD ⊔ X = w.HN := by
  classical
  by_cases h : X ≤ w.HD
  · exact Or.inl h
  right
  have a := (biggest w.D).extend (show w.D ≤ w.N from inf_le_right) d.nd
  have p := a.join o
  have lo : w.HD < w.HD ⊔ X := ⟨le_sup_left, fun l => h (le_sup_right.trans l)⟩
  by_contra ne
  have hi : w.HD ⊔ X < w.HN := lt_of_le_of_ne p.top ne
  have bot : cdK w.N < cdK w.D :=
    ⟨d.kn, fun l => d.out ((a.swap.reverse (biggest w.N).swap l).trans (biggest w.D).left)⟩
  have can := can_rank w.D
  let n := Nat.find can
  have rm : Ranked w.M (n + 2) := rank_M w d.hb d.hs d.md (Nat.find_spec can)
  obtain ⟨r, bound, strict⟩ := ranked_iso w.iso.some.symm rm
  have range (A E : Subgroup P) (k : Opt w.D A E) : 1 ≤ r A E ∧ r A E ≤ n := by
    have opt := k.extend (show w.D ≤ w.N from inf_le_right) d.nd
    have l := strict _ _ _ _ (biggest w.N).swap opt (bot.trans_le k.bottom)
    have u := strict _ _ _ _ opt p (k.top.trans_lt lo)
    have v := strict _ _ _ _ p (biggest w.N) hi
    have b := bound _ _ (biggest w.N)
    omega
  have hn := range _ _ (biggest w.D)
  have shorter : Ranked w.D (n - 1) := by
    refine ⟨fun A E => r A E - 1, ?_, ?_⟩
    · intro A E k
      exact Nat.sub_le_sub_right (range _ _ k).2 _
    · intro A E C F k j lt
      have := range _ _ k
      have sl := strict _ _ _ _ (k.extend inf_le_right d.nd) (j.extend inf_le_right d.nd) lt
      dsimp only
      omega
  exact Nat.find_min can (Nat.sub_lt (hn.1.trans hn.2) (by decide : 0 < 1)) shorter

end Data

"""
tail=sect('-- If q separates','end O1\n')
tail=tail.replace('w.W','w.SD').replace('d.br.full','d.full').replace('xd.2).symm','xd).symm').replace('(sl hv).2).symm','(sl hv)).symm')
tail=tail.replace('best ', 'biggest ').replace('d.topN.left','(biggest w.N).left')
tail=tail.replace('Opt w.D (mass w.D)','Opt w.D')
for x in ['o','s.opt']:
    tail=tail.replace('('+x+'.enlarge (show w.D ≤ w.M from inf_le_left)).send e','imageOpt e d.md '+x)
tail=tail.replace('d.cover p.flip','d.cover p.swap')
tail=tail.replace('(((biggest w.D).enlarge inf_le_right).flip.join p.flip d.bn).flip','(((biggest w.D).extend inf_le_right d.nd).swap.join p.swap).swap')
tail=tail.replace('right, h.cent⟩, h.eq⟩','right, h.comm⟩, h.eq.trans d.nd.symm⟩')
tail=re.sub(r'\b(send|send_card)\b',r'L10.\1',tail)
tail=tail.replace('-- X = D_i, F = F_i.  At i = 0 use Z = H_M; subsequently Z = F_{i-1}.','-- X = X_i, F = F_i, Z = F_{i-1}, starting at i = 1.')
footer="""
/-- Uniform plane transport, L4b/leaf_O5d_1_draft.md §§2–4.
The escape and square comparisons use finite ranges, as in the O1 argument. -/
theorem close (w : Witness P) (full : w.M ⊔ w.N = ⊤) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2) : False :=
  (setup full hb plane hs middle).contradiction

end O5Uniform

"""
start=src.index('/-- [OPEN] L3/leaf_O5_draft.md §3 O5d-1')
end=src.index('theorem leaf_O5 (',start)
leaves=src[start:end].replace('  sorry','  exact O5Uniform.close w c.full hb plane hs middle').replace('[OPEN] L3/leaf_O5_draft.md §3', '[CLOSED-VERIFIED] L4b/leaf_O5d_1_draft.md,')
out=src[:start]+header+idx+cover+tail+footer+leaves+src[end:]
Path(r'L4d\leaf_O5d_1.lean').write_bytes(out.encode('utf8'))
