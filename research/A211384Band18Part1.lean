import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 3000 through 5999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_250 : window 250 25 := by decide +kernel
private theorem sub_275 : window 275 25 := by decide +kernel
private theorem sub_300 : window 300 25 := by decide +kernel
private theorem sub_325 : window 325 25 := by decide +kernel
private theorem sub_350 : window 350 25 := by decide +kernel
private theorem sub_375 : window 375 25 := by decide +kernel
private theorem sub_400 : window 400 25 := by decide +kernel
private theorem sub_425 : window 425 25 := by decide +kernel
private theorem sub_450 : window 450 25 := by decide +kernel
private theorem sub_475 : window 475 25 := by decide +kernel

theorem sweep_1 : window 250 250 :=
  (window.add (window.add (window.add sub_250 sub_275) (window.add sub_300 (window.add sub_325 sub_350))) (window.add (window.add sub_375 sub_400) (window.add sub_425 (window.add sub_450 sub_475))))

end A211384Band18
#print axioms A211384Band18.sweep_1
