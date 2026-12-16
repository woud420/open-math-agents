import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1282500 through 1304999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_14250 : window 14250 25 := by decide +kernel
private theorem sub_14275 : window 14275 25 := by decide +kernel
private theorem sub_14300 : window 14300 25 := by decide +kernel
private theorem sub_14325 : window 14325 25 := by decide +kernel
private theorem sub_14350 : window 14350 25 := by decide +kernel
private theorem sub_14375 : window 14375 25 := by decide +kernel
private theorem sub_14400 : window 14400 25 := by decide +kernel
private theorem sub_14425 : window 14425 25 := by decide +kernel
private theorem sub_14450 : window 14450 25 := by decide +kernel
private theorem sub_14475 : window 14475 25 := by decide +kernel

theorem sweep_57 : window 14250 250 :=
  (window.add (window.add (window.add sub_14250 sub_14275) (window.add sub_14300 (window.add sub_14325 sub_14350))) (window.add (window.add sub_14375 sub_14400) (window.add sub_14425 (window.add sub_14450 sub_14475))))

end A211384Six18
#print axioms A211384Six18.sweep_57
