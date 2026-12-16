import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 540000 through 562499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_6000 : window 6000 25 := by decide +kernel
private theorem sub_6025 : window 6025 25 := by decide +kernel
private theorem sub_6050 : window 6050 25 := by decide +kernel
private theorem sub_6075 : window 6075 25 := by decide +kernel
private theorem sub_6100 : window 6100 25 := by decide +kernel
private theorem sub_6125 : window 6125 25 := by decide +kernel
private theorem sub_6150 : window 6150 25 := by decide +kernel
private theorem sub_6175 : window 6175 25 := by decide +kernel
private theorem sub_6200 : window 6200 25 := by decide +kernel
private theorem sub_6225 : window 6225 25 := by decide +kernel

theorem sweep_24 : window 6000 250 :=
  (window.add (window.add (window.add sub_6000 sub_6025) (window.add sub_6050 (window.add sub_6075 sub_6100))) (window.add (window.add sub_6125 sub_6150) (window.add sub_6175 (window.add sub_6200 sub_6225))))

end A211384Six18
#print axioms A211384Six18.sweep_24
