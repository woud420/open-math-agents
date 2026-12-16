import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1125000 through 1147499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_12500 : window 12500 25 := by decide +kernel
private theorem sub_12525 : window 12525 25 := by decide +kernel
private theorem sub_12550 : window 12550 25 := by decide +kernel
private theorem sub_12575 : window 12575 25 := by decide +kernel
private theorem sub_12600 : window 12600 25 := by decide +kernel
private theorem sub_12625 : window 12625 25 := by decide +kernel
private theorem sub_12650 : window 12650 25 := by decide +kernel
private theorem sub_12675 : window 12675 25 := by decide +kernel
private theorem sub_12700 : window 12700 25 := by decide +kernel
private theorem sub_12725 : window 12725 25 := by decide +kernel

theorem sweep_50 : window 12500 250 :=
  (window.add (window.add (window.add sub_12500 sub_12525) (window.add sub_12550 (window.add sub_12575 sub_12600))) (window.add (window.add sub_12625 sub_12650) (window.add sub_12675 (window.add sub_12700 sub_12725))))

end A211384Six18
#print axioms A211384Six18.sweep_50
