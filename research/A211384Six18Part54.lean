import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1215000 through 1237499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_13500 : window 13500 25 := by decide +kernel
private theorem sub_13525 : window 13525 25 := by decide +kernel
private theorem sub_13550 : window 13550 25 := by decide +kernel
private theorem sub_13575 : window 13575 25 := by decide +kernel
private theorem sub_13600 : window 13600 25 := by decide +kernel
private theorem sub_13625 : window 13625 25 := by decide +kernel
private theorem sub_13650 : window 13650 25 := by decide +kernel
private theorem sub_13675 : window 13675 25 := by decide +kernel
private theorem sub_13700 : window 13700 25 := by decide +kernel
private theorem sub_13725 : window 13725 25 := by decide +kernel

theorem sweep_54 : window 13500 250 :=
  (window.add (window.add (window.add sub_13500 sub_13525) (window.add sub_13550 (window.add sub_13575 sub_13600))) (window.add (window.add sub_13625 sub_13650) (window.add sub_13675 (window.add sub_13700 sub_13725))))

end A211384Six18
#print axioms A211384Six18.sweep_54
