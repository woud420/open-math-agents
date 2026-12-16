import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 495000 through 517499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_5500 : window 5500 25 := by decide +kernel
private theorem sub_5525 : window 5525 25 := by decide +kernel
private theorem sub_5550 : window 5550 25 := by decide +kernel
private theorem sub_5575 : window 5575 25 := by decide +kernel
private theorem sub_5600 : window 5600 25 := by decide +kernel
private theorem sub_5625 : window 5625 25 := by decide +kernel
private theorem sub_5650 : window 5650 25 := by decide +kernel
private theorem sub_5675 : window 5675 25 := by decide +kernel
private theorem sub_5700 : window 5700 25 := by decide +kernel
private theorem sub_5725 : window 5725 25 := by decide +kernel

theorem sweep_22 : window 5500 250 :=
  (window.add (window.add (window.add sub_5500 sub_5525) (window.add sub_5550 (window.add sub_5575 sub_5600))) (window.add (window.add sub_5625 sub_5650) (window.add sub_5675 (window.add sub_5700 sub_5725))))

end A211384Six18
#print axioms A211384Six18.sweep_22
