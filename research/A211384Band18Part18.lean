import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 54000 through 56999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_4500 : window 4500 25 := by decide +kernel
private theorem sub_4525 : window 4525 25 := by decide +kernel
private theorem sub_4550 : window 4550 25 := by decide +kernel
private theorem sub_4575 : window 4575 25 := by decide +kernel
private theorem sub_4600 : window 4600 25 := by decide +kernel
private theorem sub_4625 : window 4625 25 := by decide +kernel
private theorem sub_4650 : window 4650 25 := by decide +kernel
private theorem sub_4675 : window 4675 25 := by decide +kernel
private theorem sub_4700 : window 4700 25 := by decide +kernel
private theorem sub_4725 : window 4725 25 := by decide +kernel

theorem sweep_18 : window 4500 250 :=
  (window.add (window.add (window.add sub_4500 sub_4525) (window.add sub_4550 (window.add sub_4575 sub_4600))) (window.add (window.add sub_4625 sub_4650) (window.add sub_4675 (window.add sub_4700 sub_4725))))

end A211384Band18
#print axioms A211384Band18.sweep_18
