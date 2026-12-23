"""Run from B-distinguished with -B; retain counts but not millions of word records."""
import collections
import sys
from pathlib import Path

sys.path.insert(0, str(Path.cwd()))
import family_search

family_search.WORDS = collections.deque(maxlen=0)
for L, B in [(5,6),(5,10),(6,3),(6,4),(7,3),(8,2),(7,5),(8,3),(5,22),(6,6)]:
    stat, hits = family_search.search(L, B)
    print(L, B, stat, hits[:10], flush=True)
