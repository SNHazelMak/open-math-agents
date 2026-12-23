from pathlib import Path
import sys
s = Path('..\\Skeleton.lean').read_text(encoding='utf8')
def lines(a,b):
    return '\n'.join(s.splitlines()[a-1:b])+'\n'
defs = 'import Mathlib\n\n'+s[s.index('-- BEGIN DEFS'):s.index('-- END DEFS')+11]+'\n'
base = lines(695,698)+lines(787,791)+lines(836,848)+'\nend Direct\nnamespace Direct.PrimeReduction\nvariable {G H : Type} [Group G] [Group H]\n'+lines(1268,1289)+lines(1304,1327)+'\nend Separation\nend Direct.PrimeReduction\n'
full = lines(695,912)+lines(978,992)+lines(1050,1074)+lines(1098,1104)+lines(1120,1710)
full += lines(1711,1733).replace('nil_case (hn','odd_case (ho : Odd (Nat.card G)) (hn').replace('p.Prime ∧ OnCycle','p.Prime ∧ p ≠ 2 ∧ OnCycle').replace('p.property,\n    ⟨inferInstance,hp','p.property,?_,\n    ⟨inferInstance,hp').replace('  apply extract','  · intro h2\n    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (h2 ▸ Nat.dvd_of_mem_primeFactors p.property))\n  apply extract')
parts = [Path('TtoC_'+p+'.inc').read_text(encoding='utf8') for p in ['weak','strict','abelian','assembly'] if Path('TtoC_'+p+'.inc').exists()]
target = '''
end Twist

theorem twist_to_odd (G K N : Type) [Group G] [Group K] [Group N] (hG : OnCycle G)
    (hd : DirectShape G K N) (heven : Even (Nat.card (Abelianization K))) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ p ≠ 2 ∧ OnCycle H ∧ IsPGroup p H := by
  sorry
'''
if Path('TtoC_target.inc').exists():
    target=Path('TtoC_target.inc').read_text(encoding='utf8')
Path('TtoC_a1.lean').write_text(defs+(full if 'full' in sys.argv else base)+'\n'.join(parts)+target+'\nend MO27861Skel\n',encoding='utf8')
