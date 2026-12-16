import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 0 through 2999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_0 : window 0 25 := by decide +kernel
private theorem sub_25 : window 25 25 := by decide +kernel
private theorem sub_50 : window 50 25 := by decide +kernel
private theorem sub_75 : window 75 25 := by decide +kernel
private theorem sub_100 : window 100 25 := by decide +kernel
private theorem sub_125 : window 125 25 := by decide +kernel
private theorem sub_150 : window 150 25 := by decide +kernel
private theorem sub_175 : window 175 25 := by decide +kernel
private theorem sub_200 : window 200 25 := by decide +kernel
private theorem sub_225 : window 225 25 := by decide +kernel

theorem sweep_0 : window 0 250 :=
  (window.add (window.add (window.add sub_0 sub_25) (window.add sub_50 (window.add sub_75 sub_100))) (window.add (window.add sub_125 sub_150) (window.add sub_175 (window.add sub_200 sub_225))))

end A211384Band18
#print axioms A211384Band18.sweep_0
