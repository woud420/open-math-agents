import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 877500 through 899999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_9750 : window 9750 25 := by decide +kernel
private theorem sub_9775 : window 9775 25 := by decide +kernel
private theorem sub_9800 : window 9800 25 := by decide +kernel
private theorem sub_9825 : window 9825 25 := by decide +kernel
private theorem sub_9850 : window 9850 25 := by decide +kernel
private theorem sub_9875 : window 9875 25 := by decide +kernel
private theorem sub_9900 : window 9900 25 := by decide +kernel
private theorem sub_9925 : window 9925 25 := by decide +kernel
private theorem sub_9950 : window 9950 25 := by decide +kernel
private theorem sub_9975 : window 9975 25 := by decide +kernel

theorem sweep_39 : window 9750 250 :=
  (window.add (window.add (window.add sub_9750 sub_9775) (window.add sub_9800 (window.add sub_9825 sub_9850))) (window.add (window.add sub_9875 sub_9900) (window.add sub_9925 (window.add sub_9950 sub_9975))))

end A211384Six18
#print axioms A211384Six18.sweep_39
