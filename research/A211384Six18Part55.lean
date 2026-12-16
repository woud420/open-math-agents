import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1237500 through 1259999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_13750 : window 13750 25 := by decide +kernel
private theorem sub_13775 : window 13775 25 := by decide +kernel
private theorem sub_13800 : window 13800 25 := by decide +kernel
private theorem sub_13825 : window 13825 25 := by decide +kernel
private theorem sub_13850 : window 13850 25 := by decide +kernel
private theorem sub_13875 : window 13875 25 := by decide +kernel
private theorem sub_13900 : window 13900 25 := by decide +kernel
private theorem sub_13925 : window 13925 25 := by decide +kernel
private theorem sub_13950 : window 13950 25 := by decide +kernel
private theorem sub_13975 : window 13975 25 := by decide +kernel

theorem sweep_55 : window 13750 250 :=
  (window.add (window.add (window.add sub_13750 sub_13775) (window.add sub_13800 (window.add sub_13825 sub_13850))) (window.add (window.add sub_13875 sub_13900) (window.add sub_13925 (window.add sub_13950 sub_13975))))

end A211384Six18
#print axioms A211384Six18.sweep_55
