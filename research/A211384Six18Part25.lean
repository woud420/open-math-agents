import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 562500 through 584999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_6250 : window 6250 25 := by decide +kernel
private theorem sub_6275 : window 6275 25 := by decide +kernel
private theorem sub_6300 : window 6300 25 := by decide +kernel
private theorem sub_6325 : window 6325 25 := by decide +kernel
private theorem sub_6350 : window 6350 25 := by decide +kernel
private theorem sub_6375 : window 6375 25 := by decide +kernel
private theorem sub_6400 : window 6400 25 := by decide +kernel
private theorem sub_6425 : window 6425 25 := by decide +kernel
private theorem sub_6450 : window 6450 25 := by decide +kernel
private theorem sub_6475 : window 6475 25 := by decide +kernel

theorem sweep_25 : window 6250 250 :=
  (window.add (window.add (window.add sub_6250 sub_6275) (window.add sub_6300 (window.add sub_6325 sub_6350))) (window.add (window.add sub_6375 sub_6400) (window.add sub_6425 (window.add sub_6450 sub_6475))))

end A211384Six18
#print axioms A211384Six18.sweep_25
