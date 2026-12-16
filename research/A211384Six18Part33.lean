import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 742500 through 764999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_8250 : window 8250 25 := by decide +kernel
private theorem sub_8275 : window 8275 25 := by decide +kernel
private theorem sub_8300 : window 8300 25 := by decide +kernel
private theorem sub_8325 : window 8325 25 := by decide +kernel
private theorem sub_8350 : window 8350 25 := by decide +kernel
private theorem sub_8375 : window 8375 25 := by decide +kernel
private theorem sub_8400 : window 8400 25 := by decide +kernel
private theorem sub_8425 : window 8425 25 := by decide +kernel
private theorem sub_8450 : window 8450 25 := by decide +kernel
private theorem sub_8475 : window 8475 25 := by decide +kernel

theorem sweep_33 : window 8250 250 :=
  (window.add (window.add (window.add sub_8250 sub_8275) (window.add sub_8300 (window.add sub_8325 sub_8350))) (window.add (window.add sub_8375 sub_8400) (window.add sub_8425 (window.add sub_8450 sub_8475))))

end A211384Six18
#print axioms A211384Six18.sweep_33
