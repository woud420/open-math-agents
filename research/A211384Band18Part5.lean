import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 15000 through 17999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_1250 : window 1250 25 := by decide +kernel
private theorem sub_1275 : window 1275 25 := by decide +kernel
private theorem sub_1300 : window 1300 25 := by decide +kernel
private theorem sub_1325 : window 1325 25 := by decide +kernel
private theorem sub_1350 : window 1350 25 := by decide +kernel
private theorem sub_1375 : window 1375 25 := by decide +kernel
private theorem sub_1400 : window 1400 25 := by decide +kernel
private theorem sub_1425 : window 1425 25 := by decide +kernel
private theorem sub_1450 : window 1450 25 := by decide +kernel
private theorem sub_1475 : window 1475 25 := by decide +kernel

theorem sweep_5 : window 1250 250 :=
  (window.add (window.add (window.add sub_1250 sub_1275) (window.add sub_1300 (window.add sub_1325 sub_1350))) (window.add (window.add sub_1375 sub_1400) (window.add sub_1425 (window.add sub_1450 sub_1475))))

end A211384Band18
#print axioms A211384Band18.sweep_5
