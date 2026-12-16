import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1305000 through 1327499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_14500 : window 14500 25 := by decide +kernel
private theorem sub_14525 : window 14525 25 := by decide +kernel
private theorem sub_14550 : window 14550 25 := by decide +kernel
private theorem sub_14575 : window 14575 25 := by decide +kernel
private theorem sub_14600 : window 14600 25 := by decide +kernel
private theorem sub_14625 : window 14625 25 := by decide +kernel
private theorem sub_14650 : window 14650 25 := by decide +kernel
private theorem sub_14675 : window 14675 25 := by decide +kernel
private theorem sub_14700 : window 14700 25 := by decide +kernel
private theorem sub_14725 : window 14725 25 := by decide +kernel

theorem sweep_58 : window 14500 250 :=
  (window.add (window.add (window.add sub_14500 sub_14525) (window.add sub_14550 (window.add sub_14575 sub_14600))) (window.add (window.add sub_14625 sub_14650) (window.add sub_14675 (window.add sub_14700 sub_14725))))

end A211384Six18
#print axioms A211384Six18.sweep_58
