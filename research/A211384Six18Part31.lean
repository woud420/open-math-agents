import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 697500 through 719999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_7750 : window 7750 25 := by decide +kernel
private theorem sub_7775 : window 7775 25 := by decide +kernel
private theorem sub_7800 : window 7800 25 := by decide +kernel
private theorem sub_7825 : window 7825 25 := by decide +kernel
private theorem sub_7850 : window 7850 25 := by decide +kernel
private theorem sub_7875 : window 7875 25 := by decide +kernel
private theorem sub_7900 : window 7900 25 := by decide +kernel
private theorem sub_7925 : window 7925 25 := by decide +kernel
private theorem sub_7950 : window 7950 25 := by decide +kernel
private theorem sub_7975 : window 7975 25 := by decide +kernel

theorem sweep_31 : window 7750 250 :=
  (window.add (window.add (window.add sub_7750 sub_7775) (window.add sub_7800 (window.add sub_7825 sub_7850))) (window.add (window.add sub_7875 sub_7900) (window.add sub_7925 (window.add sub_7950 sub_7975))))

end A211384Six18
#print axioms A211384Six18.sweep_31
