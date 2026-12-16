import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 1327500 through 1349999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_14750 : window 14750 25 := by decide +kernel
private theorem sub_14775 : window 14775 25 := by decide +kernel
private theorem sub_14800 : window 14800 25 := by decide +kernel
private theorem sub_14825 : window 14825 25 := by decide +kernel
private theorem sub_14850 : window 14850 25 := by decide +kernel
private theorem sub_14875 : window 14875 25 := by decide +kernel
private theorem sub_14900 : window 14900 25 := by decide +kernel
private theorem sub_14925 : window 14925 25 := by decide +kernel
private theorem sub_14950 : window 14950 25 := by decide +kernel
private theorem sub_14975 : window 14975 25 := by decide +kernel

theorem sweep_59 : window 14750 250 :=
  (window.add (window.add (window.add sub_14750 sub_14775) (window.add sub_14800 (window.add sub_14825 sub_14850))) (window.add (window.add sub_14875 sub_14900) (window.add sub_14925 (window.add sub_14950 sub_14975))))

end A211384Six18
#print axioms A211384Six18.sweep_59
