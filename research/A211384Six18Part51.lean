import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1147500 through 1169999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_12750 : window 12750 25 := by decide +kernel
private theorem sub_12775 : window 12775 25 := by decide +kernel
private theorem sub_12800 : window 12800 25 := by decide +kernel
private theorem sub_12825 : window 12825 25 := by decide +kernel
private theorem sub_12850 : window 12850 25 := by decide +kernel
private theorem sub_12875 : window 12875 25 := by decide +kernel
private theorem sub_12900 : window 12900 25 := by decide +kernel
private theorem sub_12925 : window 12925 25 := by decide +kernel
private theorem sub_12950 : window 12950 25 := by decide +kernel
private theorem sub_12975 : window 12975 25 := by decide +kernel

theorem sweep_51 : window 12750 250 :=
  (window.add (window.add (window.add sub_12750 sub_12775) (window.add sub_12800 (window.add sub_12825 sub_12850))) (window.add (window.add sub_12875 sub_12900) (window.add sub_12925 (window.add sub_12950 sub_12975))))

end A211384Six18
#print axioms A211384Six18.sweep_51
