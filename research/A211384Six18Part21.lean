import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 472500 through 494999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_5250 : window 5250 25 := by decide +kernel
private theorem sub_5275 : window 5275 25 := by decide +kernel
private theorem sub_5300 : window 5300 25 := by decide +kernel
private theorem sub_5325 : window 5325 25 := by decide +kernel
private theorem sub_5350 : window 5350 25 := by decide +kernel
private theorem sub_5375 : window 5375 25 := by decide +kernel
private theorem sub_5400 : window 5400 25 := by decide +kernel
private theorem sub_5425 : window 5425 25 := by decide +kernel
private theorem sub_5450 : window 5450 25 := by decide +kernel
private theorem sub_5475 : window 5475 25 := by decide +kernel

theorem sweep_21 : window 5250 250 :=
  (window.add (window.add (window.add sub_5250 sub_5275) (window.add sub_5300 (window.add sub_5325 sub_5350))) (window.add (window.add sub_5375 sub_5400) (window.add sub_5425 (window.add sub_5450 sub_5475))))

end A211384Six18
#print axioms A211384Six18.sweep_21
