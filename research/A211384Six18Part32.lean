import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 720000 through 742499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_8000 : window 8000 25 := by decide +kernel
private theorem sub_8025 : window 8025 25 := by decide +kernel
private theorem sub_8050 : window 8050 25 := by decide +kernel
private theorem sub_8075 : window 8075 25 := by decide +kernel
private theorem sub_8100 : window 8100 25 := by decide +kernel
private theorem sub_8125 : window 8125 25 := by decide +kernel
private theorem sub_8150 : window 8150 25 := by decide +kernel
private theorem sub_8175 : window 8175 25 := by decide +kernel
private theorem sub_8200 : window 8200 25 := by decide +kernel
private theorem sub_8225 : window 8225 25 := by decide +kernel

theorem sweep_32 : window 8000 250 :=
  (window.add (window.add (window.add sub_8000 sub_8025) (window.add sub_8050 (window.add sub_8075 sub_8100))) (window.add (window.add sub_8125 sub_8150) (window.add sub_8175 (window.add sub_8200 sub_8225))))

end A211384Six18
#print axioms A211384Six18.sweep_32
