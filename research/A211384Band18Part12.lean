import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 36000 through 38999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_3000 : window 3000 25 := by decide +kernel
private theorem sub_3025 : window 3025 25 := by decide +kernel
private theorem sub_3050 : window 3050 25 := by decide +kernel
private theorem sub_3075 : window 3075 25 := by decide +kernel
private theorem sub_3100 : window 3100 25 := by decide +kernel
private theorem sub_3125 : window 3125 25 := by decide +kernel
private theorem sub_3150 : window 3150 25 := by decide +kernel
private theorem sub_3175 : window 3175 25 := by decide +kernel
private theorem sub_3200 : window 3200 25 := by decide +kernel
private theorem sub_3225 : window 3225 25 := by decide +kernel

theorem sweep_12 : window 3000 250 :=
  (window.add (window.add (window.add sub_3000 sub_3025) (window.add sub_3050 (window.add sub_3075 sub_3100))) (window.add (window.add sub_3125 sub_3150) (window.add sub_3175 (window.add sub_3200 sub_3225))))

end A211384Band18
#print axioms A211384Band18.sweep_12
