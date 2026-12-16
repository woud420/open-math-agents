import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 652500 through 674999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_7250 : window 7250 25 := by decide +kernel
private theorem sub_7275 : window 7275 25 := by decide +kernel
private theorem sub_7300 : window 7300 25 := by decide +kernel
private theorem sub_7325 : window 7325 25 := by decide +kernel
private theorem sub_7350 : window 7350 25 := by decide +kernel
private theorem sub_7375 : window 7375 25 := by decide +kernel
private theorem sub_7400 : window 7400 25 := by decide +kernel
private theorem sub_7425 : window 7425 25 := by decide +kernel
private theorem sub_7450 : window 7450 25 := by decide +kernel
private theorem sub_7475 : window 7475 25 := by decide +kernel

theorem sweep_29 : window 7250 250 :=
  (window.add (window.add (window.add sub_7250 sub_7275) (window.add sub_7300 (window.add sub_7325 sub_7350))) (window.add (window.add sub_7375 sub_7400) (window.add sub_7425 (window.add sub_7450 sub_7475))))

end A211384Six18
#print axioms A211384Six18.sweep_29
