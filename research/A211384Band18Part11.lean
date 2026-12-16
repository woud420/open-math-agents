import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 33000 through 35999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_2750 : window 2750 25 := by decide +kernel
private theorem sub_2775 : window 2775 25 := by decide +kernel
private theorem sub_2800 : window 2800 25 := by decide +kernel
private theorem sub_2825 : window 2825 25 := by decide +kernel
private theorem sub_2850 : window 2850 25 := by decide +kernel
private theorem sub_2875 : window 2875 25 := by decide +kernel
private theorem sub_2900 : window 2900 25 := by decide +kernel
private theorem sub_2925 : window 2925 25 := by decide +kernel
private theorem sub_2950 : window 2950 25 := by decide +kernel
private theorem sub_2975 : window 2975 25 := by decide +kernel

theorem sweep_11 : window 2750 250 :=
  (window.add (window.add (window.add sub_2750 sub_2775) (window.add sub_2800 (window.add sub_2825 sub_2850))) (window.add (window.add sub_2875 sub_2900) (window.add sub_2925 (window.add sub_2950 sub_2975))))

end A211384Band18
#print axioms A211384Band18.sweep_11
