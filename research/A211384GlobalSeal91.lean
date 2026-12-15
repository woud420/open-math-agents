import A211384GlobalSieveFast

namespace A211384GreedyTable.Fifth
set_option maxRecDepth 48000
set_option maxHeartbeats 50000000

private theorem g1 : gated [2] base91 cuts91 tails91=true := by decide +kernel
private theorem g2 : gated [3,5,7] base91 cuts91 tails91=true := by decide +kernel
private theorem g3 : gated [11,13,17,19,23,29,31] base91 cuts91 tails91=true := by decide +kernel
private theorem g4 : gated [37,41,43,47,53,59,61,67,71,73] base91 cuts91 tails91=true := by decide +kernel
private theorem g5 : gated [79,83,89,97,101,103,107,109,113,127,131] base91 cuts91 tails91=true := by decide +kernel

theorem checked91 : Small131 base91 cuts91 tails91 91 :=
  ⟨gate_piece g1 (gate_piece g2 (gate_piece g3 (gate_piece g4 g5))),by decide,cut91_ok⟩

#print axioms checked91
end A211384GreedyTable.Fifth
