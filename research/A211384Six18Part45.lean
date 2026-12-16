import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1012500 through 1034999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_11250 : window 11250 25 := by decide +kernel
private theorem sub_11275 : window 11275 25 := by decide +kernel
private theorem sub_11300 : window 11300 25 := by decide +kernel
private theorem sub_11325 : window 11325 25 := by decide +kernel
private theorem sub_11350 : window 11350 25 := by decide +kernel
private theorem sub_11375 : window 11375 25 := by decide +kernel
private theorem sub_11400 : window 11400 25 := by decide +kernel
private theorem sub_11425 : window 11425 25 := by decide +kernel
private theorem sub_11450 : window 11450 25 := by decide +kernel
private theorem sub_11475 : window 11475 25 := by decide +kernel

theorem sweep_45 : window 11250 250 :=
  (window.add (window.add (window.add sub_11250 sub_11275) (window.add sub_11300 (window.add sub_11325 sub_11350))) (window.add (window.add sub_11375 sub_11400) (window.add sub_11425 (window.add sub_11450 sub_11475))))

end A211384Six18
#print axioms A211384Six18.sweep_45
