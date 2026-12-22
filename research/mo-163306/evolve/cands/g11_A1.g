# Y = SmallGroup(64,90) : C4 has a split index-two kernel U of order 128.
# P = (V4 x V4) : Y, with Y/U interchanging the V4 factors. Simultaneous
# order-three rotation extends the complement to SmallGroup(96,70).
# N = diagonal(V4) x Y; M is the preimage of SmallGroup(64,90).
# Use the pc code to avoid recomputing the automorphism classes of the bridge.
Candidate := function()
  return PcGroupCode(41420597936182100037622223221127582592363756194077875503151201162162181,4096);
end;
