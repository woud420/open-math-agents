import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 585000 through 607499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_6500 : window 6500 25 := by decide +kernel
private theorem sub_6525 : window 6525 25 := by decide +kernel
private theorem sub_6550 : window 6550 25 := by decide +kernel
private theorem sub_6575 : window 6575 25 := by decide +kernel
private theorem sub_6600 : window 6600 25 := by decide +kernel
private theorem sub_6625 : window 6625 25 := by decide +kernel
private theorem sub_6650 : window 6650 25 := by decide +kernel
private theorem sub_6675 : window 6675 25 := by decide +kernel
private theorem sub_6700 : window 6700 25 := by decide +kernel
private theorem sub_6725 : window 6725 25 := by decide +kernel

theorem sweep_26 : window 6500 250 :=
  (window.add (window.add (window.add sub_6500 sub_6525) (window.add sub_6550 (window.add sub_6575 sub_6600))) (window.add (window.add sub_6625 sub_6650) (window.add sub_6675 (window.add sub_6700 sub_6725))))

end A211384Six18
#print axioms A211384Six18.sweep_26
