import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 787500 through 809999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_8750 : window 8750 25 := by decide +kernel
private theorem sub_8775 : window 8775 25 := by decide +kernel
private theorem sub_8800 : window 8800 25 := by decide +kernel
private theorem sub_8825 : window 8825 25 := by decide +kernel
private theorem sub_8850 : window 8850 25 := by decide +kernel
private theorem sub_8875 : window 8875 25 := by decide +kernel
private theorem sub_8900 : window 8900 25 := by decide +kernel
private theorem sub_8925 : window 8925 25 := by decide +kernel
private theorem sub_8950 : window 8950 25 := by decide +kernel
private theorem sub_8975 : window 8975 25 := by decide +kernel

theorem sweep_35 : window 8750 250 :=
  (window.add (window.add (window.add sub_8750 sub_8775) (window.add sub_8800 (window.add sub_8825 sub_8850))) (window.add (window.add sub_8875 sub_8900) (window.add sub_8925 (window.add sub_8950 sub_8975))))

end A211384Six18
#print axioms A211384Six18.sweep_35
