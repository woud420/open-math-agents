import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 45000 through 47999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_3750 : window 3750 25 := by decide +kernel
private theorem sub_3775 : window 3775 25 := by decide +kernel
private theorem sub_3800 : window 3800 25 := by decide +kernel
private theorem sub_3825 : window 3825 25 := by decide +kernel
private theorem sub_3850 : window 3850 25 := by decide +kernel
private theorem sub_3875 : window 3875 25 := by decide +kernel
private theorem sub_3900 : window 3900 25 := by decide +kernel
private theorem sub_3925 : window 3925 25 := by decide +kernel
private theorem sub_3950 : window 3950 25 := by decide +kernel
private theorem sub_3975 : window 3975 25 := by decide +kernel

theorem sweep_15 : window 3750 250 :=
  (window.add (window.add (window.add sub_3750 sub_3775) (window.add sub_3800 (window.add sub_3825 sub_3850))) (window.add (window.add sub_3875 sub_3900) (window.add sub_3925 (window.add sub_3950 sub_3975))))

end A211384Band18
#print axioms A211384Band18.sweep_15
