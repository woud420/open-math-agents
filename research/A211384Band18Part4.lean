import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 12000 through 14999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_1000 : window 1000 25 := by decide +kernel
private theorem sub_1025 : window 1025 25 := by decide +kernel
private theorem sub_1050 : window 1050 25 := by decide +kernel
private theorem sub_1075 : window 1075 25 := by decide +kernel
private theorem sub_1100 : window 1100 25 := by decide +kernel
private theorem sub_1125 : window 1125 25 := by decide +kernel
private theorem sub_1150 : window 1150 25 := by decide +kernel
private theorem sub_1175 : window 1175 25 := by decide +kernel
private theorem sub_1200 : window 1200 25 := by decide +kernel
private theorem sub_1225 : window 1225 25 := by decide +kernel

theorem sweep_4 : window 1000 250 :=
  (window.add (window.add (window.add sub_1000 sub_1025) (window.add sub_1050 (window.add sub_1075 sub_1100))) (window.add (window.add sub_1125 sub_1150) (window.add sub_1175 (window.add sub_1200 sub_1225))))

end A211384Band18
#print axioms A211384Band18.sweep_4
