import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 135000 through 157499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_1500 : window 1500 25 := by decide +kernel
private theorem sub_1525 : window 1525 25 := by decide +kernel
private theorem sub_1550 : window 1550 25 := by decide +kernel
private theorem sub_1575 : window 1575 25 := by decide +kernel
private theorem sub_1600 : window 1600 25 := by decide +kernel
private theorem sub_1625 : window 1625 25 := by decide +kernel
private theorem sub_1650 : window 1650 25 := by decide +kernel
private theorem sub_1675 : window 1675 25 := by decide +kernel
private theorem sub_1700 : window 1700 25 := by decide +kernel
private theorem sub_1725 : window 1725 25 := by decide +kernel

theorem sweep_6 : window 1500 250 :=
  (window.add (window.add (window.add sub_1500 sub_1525) (window.add sub_1550 (window.add sub_1575 sub_1600))) (window.add (window.add sub_1625 sub_1650) (window.add sub_1675 (window.add sub_1700 sub_1725))))

end A211384Six18
#print axioms A211384Six18.sweep_6
