import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1170000 through 1192499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_13000 : window 13000 25 := by decide +kernel
private theorem sub_13025 : window 13025 25 := by decide +kernel
private theorem sub_13050 : window 13050 25 := by decide +kernel
private theorem sub_13075 : window 13075 25 := by decide +kernel
private theorem sub_13100 : window 13100 25 := by decide +kernel
private theorem sub_13125 : window 13125 25 := by decide +kernel
private theorem sub_13150 : window 13150 25 := by decide +kernel
private theorem sub_13175 : window 13175 25 := by decide +kernel
private theorem sub_13200 : window 13200 25 := by decide +kernel
private theorem sub_13225 : window 13225 25 := by decide +kernel

theorem sweep_52 : window 13000 250 :=
  (window.add (window.add (window.add sub_13000 sub_13025) (window.add sub_13050 (window.add sub_13075 sub_13100))) (window.add (window.add sub_13125 sub_13150) (window.add sub_13175 (window.add sub_13200 sub_13225))))

end A211384Six18
#print axioms A211384Six18.sweep_52
