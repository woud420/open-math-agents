import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1102500 through 1124999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_12250 : window 12250 25 := by decide +kernel
private theorem sub_12275 : window 12275 25 := by decide +kernel
private theorem sub_12300 : window 12300 25 := by decide +kernel
private theorem sub_12325 : window 12325 25 := by decide +kernel
private theorem sub_12350 : window 12350 25 := by decide +kernel
private theorem sub_12375 : window 12375 25 := by decide +kernel
private theorem sub_12400 : window 12400 25 := by decide +kernel
private theorem sub_12425 : window 12425 25 := by decide +kernel
private theorem sub_12450 : window 12450 25 := by decide +kernel
private theorem sub_12475 : window 12475 25 := by decide +kernel

theorem sweep_49 : window 12250 250 :=
  (window.add (window.add (window.add sub_12250 sub_12275) (window.add sub_12300 (window.add sub_12325 sub_12350))) (window.add (window.add sub_12375 sub_12400) (window.add sub_12425 (window.add sub_12450 sub_12475))))

end A211384Six18
#print axioms A211384Six18.sweep_49
