import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 57000 through 59999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_4750 : window 4750 25 := by decide +kernel
private theorem sub_4775 : window 4775 25 := by decide +kernel
private theorem sub_4800 : window 4800 25 := by decide +kernel
private theorem sub_4825 : window 4825 25 := by decide +kernel
private theorem sub_4850 : window 4850 25 := by decide +kernel
private theorem sub_4875 : window 4875 25 := by decide +kernel
private theorem sub_4900 : window 4900 25 := by decide +kernel
private theorem sub_4925 : window 4925 25 := by decide +kernel
private theorem sub_4950 : window 4950 25 := by decide +kernel
private theorem sub_4975 : window 4975 25 := by decide +kernel

theorem sweep_19 : window 4750 250 :=
  (window.add (window.add (window.add sub_4750 sub_4775) (window.add sub_4800 (window.add sub_4825 sub_4850))) (window.add (window.add sub_4875 sub_4900) (window.add sub_4925 (window.add sub_4950 sub_4975))))

end A211384Band18
#print axioms A211384Band18.sweep_19
