import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1260000 through 1282499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_14000 : window 14000 25 := by decide +kernel
private theorem sub_14025 : window 14025 25 := by decide +kernel
private theorem sub_14050 : window 14050 25 := by decide +kernel
private theorem sub_14075 : window 14075 25 := by decide +kernel
private theorem sub_14100 : window 14100 25 := by decide +kernel
private theorem sub_14125 : window 14125 25 := by decide +kernel
private theorem sub_14150 : window 14150 25 := by decide +kernel
private theorem sub_14175 : window 14175 25 := by decide +kernel
private theorem sub_14200 : window 14200 25 := by decide +kernel
private theorem sub_14225 : window 14225 25 := by decide +kernel

theorem sweep_56 : window 14000 250 :=
  (window.add (window.add (window.add sub_14000 sub_14025) (window.add sub_14050 (window.add sub_14075 sub_14100))) (window.add (window.add sub_14125 sub_14150) (window.add sub_14175 (window.add sub_14200 sub_14225))))

end A211384Six18
#print axioms A211384Six18.sweep_56
