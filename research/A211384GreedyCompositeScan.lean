import A211384GreedyClues

/-!
# Kernel checks of common divisors for composite bases
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem checked1000 : scanGates clues 0 1000=true := by
  exact scan_append (k:=500) scan_start (by decide +kernel)

theorem checked1500 : scanGates clues 0 1500=true := by
  exact scan_append (k:=500) checked1000 (by decide +kernel)

theorem checked2000 : scanGates clues 0 2000=true := by
  exact scan_append (k:=500) checked1500 (by decide +kernel)

theorem checked2500 : scanGates clues 0 2500=true := by
  exact scan_append (k:=500) checked2000 (by decide +kernel)

theorem checked3000 : scanGates clues 0 3000=true := by
  exact scan_append (k:=500) checked2500 (by decide +kernel)

theorem checked3500 : scanGates clues 0 3500=true := by
  exact scan_append (k:=500) checked3000 (by decide +kernel)

theorem checked4000 : scanGates clues 0 4000=true := by
  exact scan_append (k:=500) checked3500 (by decide +kernel)

theorem checked4500 : scanGates clues 0 4500=true := by
  exact scan_append (k:=500) checked4000 (by decide +kernel)

theorem checked5000 : scanGates clues 0 5000=true := by
  exact scan_append (k:=500) checked4500 (by decide +kernel)

theorem checked5500 : scanGates clues 0 5500=true := by
  exact scan_append (k:=500) checked5000 (by decide +kernel)

theorem checked6000 : scanGates clues 0 6000=true := by
  exact scan_append (k:=500) checked5500 (by decide +kernel)

theorem checked6500 : scanGates clues 0 6500=true := by
  exact scan_append (k:=500) checked6000 (by decide +kernel)

theorem checked7000 : scanGates clues 0 7000=true := by
  exact scan_append (k:=500) checked6500 (by decide +kernel)

theorem checked7500 : scanGates clues 0 7500=true := by
  exact scan_append (k:=500) checked7000 (by decide +kernel)

theorem checked8000 : scanGates clues 0 8000=true := by
  exact scan_append (k:=500) checked7500 (by decide +kernel)

theorem checked8500 : scanGates clues 0 8500=true := by
  exact scan_append (k:=500) checked8000 (by decide +kernel)

theorem checked9000 : scanGates clues 0 9000=true := by
  exact scan_append (k:=500) checked8500 (by decide +kernel)

theorem checked9500 : scanGates clues 0 9500=true := by
  exact scan_append (k:=500) checked9000 (by decide +kernel)

theorem checked10000 : scanGates clues 0 10000=true := by
  exact scan_append (k:=500) checked9500 (by decide +kernel)

theorem checked10001 : scanGates clues 0 10001=true := by
  exact scan_append (k:=1) checked10000 (by decide +kernel)

#print axioms checked10001
end A211384GreedyTable.Fifth
