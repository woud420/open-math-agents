import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1057500 through 1079999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_11750 : window 11750 25 := by decide +kernel
private theorem sub_11775 : window 11775 25 := by decide +kernel
private theorem sub_11800 : window 11800 25 := by decide +kernel
private theorem sub_11825 : window 11825 25 := by decide +kernel
private theorem sub_11850 : window 11850 25 := by decide +kernel
private theorem sub_11875 : window 11875 25 := by decide +kernel
private theorem sub_11900 : window 11900 25 := by decide +kernel
private theorem sub_11925 : window 11925 25 := by decide +kernel
private theorem sub_11950 : window 11950 25 := by decide +kernel
private theorem sub_11975 : window 11975 25 := by decide +kernel

theorem sweep_47 : window 11750 250 :=
  (window.add (window.add (window.add sub_11750 sub_11775) (window.add sub_11800 (window.add sub_11825 sub_11850))) (window.add (window.add sub_11875 sub_11900) (window.add sub_11925 (window.add sub_11950 sub_11975))))

end A211384Six18
#print axioms A211384Six18.sweep_47
