import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 900000 through 922499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_10000 : window 10000 25 := by decide +kernel
private theorem sub_10025 : window 10025 25 := by decide +kernel
private theorem sub_10050 : window 10050 25 := by decide +kernel
private theorem sub_10075 : window 10075 25 := by decide +kernel
private theorem sub_10100 : window 10100 25 := by decide +kernel
private theorem sub_10125 : window 10125 25 := by decide +kernel
private theorem sub_10150 : window 10150 25 := by decide +kernel
private theorem sub_10175 : window 10175 25 := by decide +kernel
private theorem sub_10200 : window 10200 25 := by decide +kernel
private theorem sub_10225 : window 10225 25 := by decide +kernel

theorem sweep_40 : window 10000 250 :=
  (window.add (window.add (window.add sub_10000 sub_10025) (window.add sub_10050 (window.add sub_10075 sub_10100))) (window.add (window.add sub_10125 sub_10150) (window.add sub_10175 (window.add sub_10200 sub_10225))))

end A211384Six18
#print axioms A211384Six18.sweep_40
