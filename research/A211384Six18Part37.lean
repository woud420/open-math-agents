import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 832500 through 854999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_9250 : window 9250 25 := by decide +kernel
private theorem sub_9275 : window 9275 25 := by decide +kernel
private theorem sub_9300 : window 9300 25 := by decide +kernel
private theorem sub_9325 : window 9325 25 := by decide +kernel
private theorem sub_9350 : window 9350 25 := by decide +kernel
private theorem sub_9375 : window 9375 25 := by decide +kernel
private theorem sub_9400 : window 9400 25 := by decide +kernel
private theorem sub_9425 : window 9425 25 := by decide +kernel
private theorem sub_9450 : window 9450 25 := by decide +kernel
private theorem sub_9475 : window 9475 25 := by decide +kernel

theorem sweep_37 : window 9250 250 :=
  (window.add (window.add (window.add sub_9250 sub_9275) (window.add sub_9300 (window.add sub_9325 sub_9350))) (window.add (window.add sub_9375 sub_9400) (window.add sub_9425 (window.add sub_9450 sub_9475))))

end A211384Six18
#print axioms A211384Six18.sweep_37
