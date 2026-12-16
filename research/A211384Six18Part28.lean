import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 630000 through 652499
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_7000 : window 7000 25 := by decide +kernel
private theorem sub_7025 : window 7025 25 := by decide +kernel
private theorem sub_7050 : window 7050 25 := by decide +kernel
private theorem sub_7075 : window 7075 25 := by decide +kernel
private theorem sub_7100 : window 7100 25 := by decide +kernel
private theorem sub_7125 : window 7125 25 := by decide +kernel
private theorem sub_7150 : window 7150 25 := by decide +kernel
private theorem sub_7175 : window 7175 25 := by decide +kernel
private theorem sub_7200 : window 7200 25 := by decide +kernel
private theorem sub_7225 : window 7225 25 := by decide +kernel

theorem sweep_28 : window 7000 250 :=
  (window.add (window.add (window.add sub_7000 sub_7025) (window.add sub_7050 (window.add sub_7075 sub_7100))) (window.add (window.add sub_7125 sub_7150) (window.add sub_7175 (window.add sub_7200 sub_7225))))

end A211384Six18
#print axioms A211384Six18.sweep_28
