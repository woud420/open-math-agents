import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1035000 through 1057499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_11500 : window 11500 25 := by decide +kernel
private theorem sub_11525 : window 11525 25 := by decide +kernel
private theorem sub_11550 : window 11550 25 := by decide +kernel
private theorem sub_11575 : window 11575 25 := by decide +kernel
private theorem sub_11600 : window 11600 25 := by decide +kernel
private theorem sub_11625 : window 11625 25 := by decide +kernel
private theorem sub_11650 : window 11650 25 := by decide +kernel
private theorem sub_11675 : window 11675 25 := by decide +kernel
private theorem sub_11700 : window 11700 25 := by decide +kernel
private theorem sub_11725 : window 11725 25 := by decide +kernel

theorem sweep_46 : window 11500 250 :=
  (window.add (window.add (window.add sub_11500 sub_11525) (window.add sub_11550 (window.add sub_11575 sub_11600))) (window.add (window.add sub_11625 sub_11650) (window.add sub_11675 (window.add sub_11700 sub_11725))))

end A211384Six18
#print axioms A211384Six18.sweep_46
