import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 855000 through 877499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_9500 : window 9500 25 := by decide +kernel
private theorem sub_9525 : window 9525 25 := by decide +kernel
private theorem sub_9550 : window 9550 25 := by decide +kernel
private theorem sub_9575 : window 9575 25 := by decide +kernel
private theorem sub_9600 : window 9600 25 := by decide +kernel
private theorem sub_9625 : window 9625 25 := by decide +kernel
private theorem sub_9650 : window 9650 25 := by decide +kernel
private theorem sub_9675 : window 9675 25 := by decide +kernel
private theorem sub_9700 : window 9700 25 := by decide +kernel
private theorem sub_9725 : window 9725 25 := by decide +kernel

theorem sweep_38 : window 9500 250 :=
  (window.add (window.add (window.add sub_9500 sub_9525) (window.add sub_9550 (window.add sub_9575 sub_9600))) (window.add (window.add sub_9625 sub_9650) (window.add sub_9675 (window.add sub_9700 sub_9725))))

end A211384Six18
#print axioms A211384Six18.sweep_38
