import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 450000 through 472499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_5000 : window 5000 25 := by decide +kernel
private theorem sub_5025 : window 5025 25 := by decide +kernel
private theorem sub_5050 : window 5050 25 := by decide +kernel
private theorem sub_5075 : window 5075 25 := by decide +kernel
private theorem sub_5100 : window 5100 25 := by decide +kernel
private theorem sub_5125 : window 5125 25 := by decide +kernel
private theorem sub_5150 : window 5150 25 := by decide +kernel
private theorem sub_5175 : window 5175 25 := by decide +kernel
private theorem sub_5200 : window 5200 25 := by decide +kernel
private theorem sub_5225 : window 5225 25 := by decide +kernel

theorem sweep_20 : window 5000 250 :=
  (window.add (window.add (window.add sub_5000 sub_5025) (window.add sub_5050 (window.add sub_5075 sub_5100))) (window.add (window.add sub_5125 sub_5150) (window.add sub_5175 (window.add sub_5200 sub_5225))))

end A211384Six18
#print axioms A211384Six18.sweep_20
