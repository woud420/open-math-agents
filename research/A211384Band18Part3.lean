import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 9000 through 11999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_750 : window 750 25 := by decide +kernel
private theorem sub_775 : window 775 25 := by decide +kernel
private theorem sub_800 : window 800 25 := by decide +kernel
private theorem sub_825 : window 825 25 := by decide +kernel
private theorem sub_850 : window 850 25 := by decide +kernel
private theorem sub_875 : window 875 25 := by decide +kernel
private theorem sub_900 : window 900 25 := by decide +kernel
private theorem sub_925 : window 925 25 := by decide +kernel
private theorem sub_950 : window 950 25 := by decide +kernel
private theorem sub_975 : window 975 25 := by decide +kernel

theorem sweep_3 : window 750 250 :=
  (window.add (window.add (window.add sub_750 sub_775) (window.add sub_800 (window.add sub_825 sub_850))) (window.add (window.add sub_875 sub_900) (window.add sub_925 (window.add sub_950 sub_975))))

end A211384Band18
#print axioms A211384Band18.sweep_3
