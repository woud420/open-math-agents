import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 30000 through 32999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_2500 : window 2500 25 := by decide +kernel
private theorem sub_2525 : window 2525 25 := by decide +kernel
private theorem sub_2550 : window 2550 25 := by decide +kernel
private theorem sub_2575 : window 2575 25 := by decide +kernel
private theorem sub_2600 : window 2600 25 := by decide +kernel
private theorem sub_2625 : window 2625 25 := by decide +kernel
private theorem sub_2650 : window 2650 25 := by decide +kernel
private theorem sub_2675 : window 2675 25 := by decide +kernel
private theorem sub_2700 : window 2700 25 := by decide +kernel
private theorem sub_2725 : window 2725 25 := by decide +kernel

theorem sweep_10 : window 2500 250 :=
  (window.add (window.add (window.add sub_2500 sub_2525) (window.add sub_2550 (window.add sub_2575 sub_2600))) (window.add (window.add sub_2625 sub_2650) (window.add sub_2675 (window.add sub_2700 sub_2725))))

end A211384Band18
#print axioms A211384Band18.sweep_10
