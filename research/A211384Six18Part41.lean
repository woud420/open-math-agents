import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 922500 through 944999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_10250 : window 10250 25 := by decide +kernel
private theorem sub_10275 : window 10275 25 := by decide +kernel
private theorem sub_10300 : window 10300 25 := by decide +kernel
private theorem sub_10325 : window 10325 25 := by decide +kernel
private theorem sub_10350 : window 10350 25 := by decide +kernel
private theorem sub_10375 : window 10375 25 := by decide +kernel
private theorem sub_10400 : window 10400 25 := by decide +kernel
private theorem sub_10425 : window 10425 25 := by decide +kernel
private theorem sub_10450 : window 10450 25 := by decide +kernel
private theorem sub_10475 : window 10475 25 := by decide +kernel

theorem sweep_41 : window 10250 250 :=
  (window.add (window.add (window.add sub_10250 sub_10275) (window.add sub_10300 (window.add sub_10325 sub_10350))) (window.add (window.add sub_10375 sub_10400) (window.add sub_10425 (window.add sub_10450 sub_10475))))

end A211384Six18
#print axioms A211384Six18.sweep_41
