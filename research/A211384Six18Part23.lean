import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 517500 through 539999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_5750 : window 5750 25 := by decide +kernel
private theorem sub_5775 : window 5775 25 := by decide +kernel
private theorem sub_5800 : window 5800 25 := by decide +kernel
private theorem sub_5825 : window 5825 25 := by decide +kernel
private theorem sub_5850 : window 5850 25 := by decide +kernel
private theorem sub_5875 : window 5875 25 := by decide +kernel
private theorem sub_5900 : window 5900 25 := by decide +kernel
private theorem sub_5925 : window 5925 25 := by decide +kernel
private theorem sub_5950 : window 5950 25 := by decide +kernel
private theorem sub_5975 : window 5975 25 := by decide +kernel

theorem sweep_23 : window 5750 250 :=
  (window.add (window.add (window.add sub_5750 sub_5775) (window.add sub_5800 (window.add sub_5825 sub_5850))) (window.add (window.add sub_5875 sub_5900) (window.add sub_5925 (window.add sub_5950 sub_5975))))

end A211384Six18
#print axioms A211384Six18.sweep_23
