import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 607500 through 629999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_6750 : window 6750 25 := by decide +kernel
private theorem sub_6775 : window 6775 25 := by decide +kernel
private theorem sub_6800 : window 6800 25 := by decide +kernel
private theorem sub_6825 : window 6825 25 := by decide +kernel
private theorem sub_6850 : window 6850 25 := by decide +kernel
private theorem sub_6875 : window 6875 25 := by decide +kernel
private theorem sub_6900 : window 6900 25 := by decide +kernel
private theorem sub_6925 : window 6925 25 := by decide +kernel
private theorem sub_6950 : window 6950 25 := by decide +kernel
private theorem sub_6975 : window 6975 25 := by decide +kernel

theorem sweep_27 : window 6750 250 :=
  (window.add (window.add (window.add sub_6750 sub_6775) (window.add sub_6800 (window.add sub_6825 sub_6850))) (window.add (window.add sub_6875 sub_6900) (window.add sub_6925 (window.add sub_6950 sub_6975))))

end A211384Six18
#print axioms A211384Six18.sweep_27
