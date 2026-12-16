import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1192500 through 1214999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_13250 : window 13250 25 := by decide +kernel
private theorem sub_13275 : window 13275 25 := by decide +kernel
private theorem sub_13300 : window 13300 25 := by decide +kernel
private theorem sub_13325 : window 13325 25 := by decide +kernel
private theorem sub_13350 : window 13350 25 := by decide +kernel
private theorem sub_13375 : window 13375 25 := by decide +kernel
private theorem sub_13400 : window 13400 25 := by decide +kernel
private theorem sub_13425 : window 13425 25 := by decide +kernel
private theorem sub_13450 : window 13450 25 := by decide +kernel
private theorem sub_13475 : window 13475 25 := by decide +kernel

theorem sweep_53 : window 13250 250 :=
  (window.add (window.add (window.add sub_13250 sub_13275) (window.add sub_13300 (window.add sub_13325 sub_13350))) (window.add (window.add sub_13375 sub_13400) (window.add sub_13425 (window.add sub_13450 sub_13475))))

end A211384Six18
#print axioms A211384Six18.sweep_53
