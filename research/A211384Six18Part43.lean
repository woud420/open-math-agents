import A211384Six18Sweep

/-!
# Kernel check of the packed inequalities on indices from 967500 through 989999
-/
namespace A211384Six18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_10750 : window 10750 25 := by decide +kernel
private theorem sub_10775 : window 10775 25 := by decide +kernel
private theorem sub_10800 : window 10800 25 := by decide +kernel
private theorem sub_10825 : window 10825 25 := by decide +kernel
private theorem sub_10850 : window 10850 25 := by decide +kernel
private theorem sub_10875 : window 10875 25 := by decide +kernel
private theorem sub_10900 : window 10900 25 := by decide +kernel
private theorem sub_10925 : window 10925 25 := by decide +kernel
private theorem sub_10950 : window 10950 25 := by decide +kernel
private theorem sub_10975 : window 10975 25 := by decide +kernel

theorem sweep_43 : window 10750 250 :=
  (window.add (window.add (window.add sub_10750 sub_10775) (window.add sub_10800 (window.add sub_10825 sub_10850))) (window.add (window.add sub_10875 sub_10900) (window.add sub_10925 (window.add sub_10950 sub_10975))))

end A211384Six18
#print axioms A211384Six18.sweep_43
