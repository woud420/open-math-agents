import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 48000 through 50999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_4000 : window 4000 25 := by decide +kernel
private theorem sub_4025 : window 4025 25 := by decide +kernel
private theorem sub_4050 : window 4050 25 := by decide +kernel
private theorem sub_4075 : window 4075 25 := by decide +kernel
private theorem sub_4100 : window 4100 25 := by decide +kernel
private theorem sub_4125 : window 4125 25 := by decide +kernel
private theorem sub_4150 : window 4150 25 := by decide +kernel
private theorem sub_4175 : window 4175 25 := by decide +kernel
private theorem sub_4200 : window 4200 25 := by decide +kernel
private theorem sub_4225 : window 4225 25 := by decide +kernel

theorem sweep_16 : window 4000 250 :=
  (window.add (window.add (window.add sub_4000 sub_4025) (window.add sub_4050 (window.add sub_4075 sub_4100))) (window.add (window.add sub_4125 sub_4150) (window.add sub_4175 (window.add sub_4200 sub_4225))))

end A211384Band18
#print axioms A211384Band18.sweep_16
