import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 39000 through 41999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_3250 : window 3250 25 := by decide +kernel
private theorem sub_3275 : window 3275 25 := by decide +kernel
private theorem sub_3300 : window 3300 25 := by decide +kernel
private theorem sub_3325 : window 3325 25 := by decide +kernel
private theorem sub_3350 : window 3350 25 := by decide +kernel
private theorem sub_3375 : window 3375 25 := by decide +kernel
private theorem sub_3400 : window 3400 25 := by decide +kernel
private theorem sub_3425 : window 3425 25 := by decide +kernel
private theorem sub_3450 : window 3450 25 := by decide +kernel
private theorem sub_3475 : window 3475 25 := by decide +kernel

theorem sweep_13 : window 3250 250 :=
  (window.add (window.add (window.add sub_3250 sub_3275) (window.add sub_3300 (window.add sub_3325 sub_3350))) (window.add (window.add sub_3375 sub_3400) (window.add sub_3425 (window.add sub_3450 sub_3475))))

end A211384Band18
#print axioms A211384Band18.sweep_13
