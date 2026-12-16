import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 42000 through 44999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_3500 : window 3500 25 := by decide +kernel
private theorem sub_3525 : window 3525 25 := by decide +kernel
private theorem sub_3550 : window 3550 25 := by decide +kernel
private theorem sub_3575 : window 3575 25 := by decide +kernel
private theorem sub_3600 : window 3600 25 := by decide +kernel
private theorem sub_3625 : window 3625 25 := by decide +kernel
private theorem sub_3650 : window 3650 25 := by decide +kernel
private theorem sub_3675 : window 3675 25 := by decide +kernel
private theorem sub_3700 : window 3700 25 := by decide +kernel
private theorem sub_3725 : window 3725 25 := by decide +kernel

theorem sweep_14 : window 3500 250 :=
  (window.add (window.add (window.add sub_3500 sub_3525) (window.add sub_3550 (window.add sub_3575 sub_3600))) (window.add (window.add sub_3625 sub_3650) (window.add sub_3675 (window.add sub_3700 sub_3725))))

end A211384Band18
#print axioms A211384Band18.sweep_14
