import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 945000 through 967499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_10500 : window 10500 25 := by decide +kernel
private theorem sub_10525 : window 10525 25 := by decide +kernel
private theorem sub_10550 : window 10550 25 := by decide +kernel
private theorem sub_10575 : window 10575 25 := by decide +kernel
private theorem sub_10600 : window 10600 25 := by decide +kernel
private theorem sub_10625 : window 10625 25 := by decide +kernel
private theorem sub_10650 : window 10650 25 := by decide +kernel
private theorem sub_10675 : window 10675 25 := by decide +kernel
private theorem sub_10700 : window 10700 25 := by decide +kernel
private theorem sub_10725 : window 10725 25 := by decide +kernel

theorem sweep_42 : window 10500 250 :=
  (window.add (window.add (window.add sub_10500 sub_10525) (window.add sub_10550 (window.add sub_10575 sub_10600))) (window.add (window.add sub_10625 sub_10650) (window.add sub_10675 (window.add sub_10700 sub_10725))))

end A211384Six18
#print axioms A211384Six18.sweep_42
