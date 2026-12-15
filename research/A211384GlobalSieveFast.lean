import A211384GlobalSieve
import A211384GlobalData91

namespace A211384GreedyTable.Fifth
set_option maxRecDepth 48000
set_option maxHeartbeats 50000000

theorem gate_piece {P Q S D T : List ℕ} (h : gated P S D T=true)
    (h' : gated Q S D T=true) : gated (P++Q) S D T=true := by
  unfold gated at *
  rw [List.all_append,h,h']
  rfl

theorem cut91_ok : checks 1 91 cuts91=true := by decide +kernel

#print axioms cut91_ok
end A211384GreedyTable.Fifth
