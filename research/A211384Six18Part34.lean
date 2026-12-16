import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 765000 through 787499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_8500 : window 8500 25 := by decide +kernel
private theorem sub_8525 : window 8525 25 := by decide +kernel
private theorem sub_8550 : window 8550 25 := by decide +kernel
private theorem sub_8575 : window 8575 25 := by decide +kernel
private theorem sub_8600 : window 8600 25 := by decide +kernel
private theorem sub_8625 : window 8625 25 := by decide +kernel
private theorem sub_8650 : window 8650 25 := by decide +kernel
private theorem sub_8675 : window 8675 25 := by decide +kernel
private theorem sub_8700 : window 8700 25 := by decide +kernel
private theorem sub_8725 : window 8725 25 := by decide +kernel

theorem sweep_34 : window 8500 250 :=
  (window.add (window.add (window.add sub_8500 sub_8525) (window.add sub_8550 (window.add sub_8575 sub_8600))) (window.add (window.add sub_8625 sub_8650) (window.add sub_8675 (window.add sub_8700 sub_8725))))

end A211384Six18
#print axioms A211384Six18.sweep_34
