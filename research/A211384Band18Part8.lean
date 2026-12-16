import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 24000 through 26999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_2000 : window 2000 25 := by decide +kernel
private theorem sub_2025 : window 2025 25 := by decide +kernel
private theorem sub_2050 : window 2050 25 := by decide +kernel
private theorem sub_2075 : window 2075 25 := by decide +kernel
private theorem sub_2100 : window 2100 25 := by decide +kernel
private theorem sub_2125 : window 2125 25 := by decide +kernel
private theorem sub_2150 : window 2150 25 := by decide +kernel
private theorem sub_2175 : window 2175 25 := by decide +kernel
private theorem sub_2200 : window 2200 25 := by decide +kernel
private theorem sub_2225 : window 2225 25 := by decide +kernel

theorem sweep_8 : window 2000 250 :=
  (window.add (window.add (window.add sub_2000 sub_2025) (window.add sub_2050 (window.add sub_2075 sub_2100))) (window.add (window.add sub_2125 sub_2150) (window.add sub_2175 (window.add sub_2200 sub_2225))))

end A211384Band18
#print axioms A211384Band18.sweep_8
