import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 675000 through 697499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_7500 : window 7500 25 := by decide +kernel
private theorem sub_7525 : window 7525 25 := by decide +kernel
private theorem sub_7550 : window 7550 25 := by decide +kernel
private theorem sub_7575 : window 7575 25 := by decide +kernel
private theorem sub_7600 : window 7600 25 := by decide +kernel
private theorem sub_7625 : window 7625 25 := by decide +kernel
private theorem sub_7650 : window 7650 25 := by decide +kernel
private theorem sub_7675 : window 7675 25 := by decide +kernel
private theorem sub_7700 : window 7700 25 := by decide +kernel
private theorem sub_7725 : window 7725 25 := by decide +kernel

theorem sweep_30 : window 7500 250 :=
  (window.add (window.add (window.add sub_7500 sub_7525) (window.add sub_7550 (window.add sub_7575 sub_7600))) (window.add (window.add sub_7625 sub_7650) (window.add sub_7675 (window.add sub_7700 sub_7725))))

end A211384Six18
#print axioms A211384Six18.sweep_30
