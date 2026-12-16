import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 810000 through 832499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_9000 : window 9000 25 := by decide +kernel
private theorem sub_9025 : window 9025 25 := by decide +kernel
private theorem sub_9050 : window 9050 25 := by decide +kernel
private theorem sub_9075 : window 9075 25 := by decide +kernel
private theorem sub_9100 : window 9100 25 := by decide +kernel
private theorem sub_9125 : window 9125 25 := by decide +kernel
private theorem sub_9150 : window 9150 25 := by decide +kernel
private theorem sub_9175 : window 9175 25 := by decide +kernel
private theorem sub_9200 : window 9200 25 := by decide +kernel
private theorem sub_9225 : window 9225 25 := by decide +kernel

theorem sweep_36 : window 9000 250 :=
  (window.add (window.add (window.add sub_9000 sub_9025) (window.add sub_9050 (window.add sub_9075 sub_9100))) (window.add (window.add sub_9125 sub_9150) (window.add sub_9175 (window.add sub_9200 sub_9225))))

end A211384Six18
#print axioms A211384Six18.sweep_36
