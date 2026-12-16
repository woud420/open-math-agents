import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 21000 through 23999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_1750 : window 1750 25 := by decide +kernel
private theorem sub_1775 : window 1775 25 := by decide +kernel
private theorem sub_1800 : window 1800 25 := by decide +kernel
private theorem sub_1825 : window 1825 25 := by decide +kernel
private theorem sub_1850 : window 1850 25 := by decide +kernel
private theorem sub_1875 : window 1875 25 := by decide +kernel
private theorem sub_1900 : window 1900 25 := by decide +kernel
private theorem sub_1925 : window 1925 25 := by decide +kernel
private theorem sub_1950 : window 1950 25 := by decide +kernel
private theorem sub_1975 : window 1975 25 := by decide +kernel

theorem sweep_7 : window 1750 250 :=
  (window.add (window.add (window.add sub_1750 sub_1775) (window.add sub_1800 (window.add sub_1825 sub_1850))) (window.add (window.add sub_1875 sub_1900) (window.add sub_1925 (window.add sub_1950 sub_1975))))

end A211384Band18
#print axioms A211384Band18.sweep_7
