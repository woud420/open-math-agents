import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 990000 through 1012499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_11000 : window 11000 25 := by decide +kernel
private theorem sub_11025 : window 11025 25 := by decide +kernel
private theorem sub_11050 : window 11050 25 := by decide +kernel
private theorem sub_11075 : window 11075 25 := by decide +kernel
private theorem sub_11100 : window 11100 25 := by decide +kernel
private theorem sub_11125 : window 11125 25 := by decide +kernel
private theorem sub_11150 : window 11150 25 := by decide +kernel
private theorem sub_11175 : window 11175 25 := by decide +kernel
private theorem sub_11200 : window 11200 25 := by decide +kernel
private theorem sub_11225 : window 11225 25 := by decide +kernel

theorem sweep_44 : window 11000 250 :=
  (window.add (window.add (window.add sub_11000 sub_11025) (window.add sub_11050 (window.add sub_11075 sub_11100))) (window.add (window.add sub_11125 sub_11150) (window.add sub_11175 (window.add sub_11200 sub_11225))))

end A211384Six18
#print axioms A211384Six18.sweep_44
