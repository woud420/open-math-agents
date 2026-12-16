import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1080000 through 1102499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_12000 : window 12000 25 := by decide +kernel
private theorem sub_12025 : window 12025 25 := by decide +kernel
private theorem sub_12050 : window 12050 25 := by decide +kernel
private theorem sub_12075 : window 12075 25 := by decide +kernel
private theorem sub_12100 : window 12100 25 := by decide +kernel
private theorem sub_12125 : window 12125 25 := by decide +kernel
private theorem sub_12150 : window 12150 25 := by decide +kernel
private theorem sub_12175 : window 12175 25 := by decide +kernel
private theorem sub_12200 : window 12200 25 := by decide +kernel
private theorem sub_12225 : window 12225 25 := by decide +kernel

theorem sweep_48 : window 12000 250 :=
  (window.add (window.add (window.add sub_12000 sub_12025) (window.add sub_12050 (window.add sub_12075 sub_12100))) (window.add (window.add sub_12125 sub_12150) (window.add sub_12175 (window.add sub_12200 sub_12225))))

end A211384Six18
#print axioms A211384Six18.sweep_48
