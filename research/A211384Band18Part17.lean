import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 51000 through 53999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_4250 : window 4250 25 := by decide +kernel
private theorem sub_4275 : window 4275 25 := by decide +kernel
private theorem sub_4300 : window 4300 25 := by decide +kernel
private theorem sub_4325 : window 4325 25 := by decide +kernel
private theorem sub_4350 : window 4350 25 := by decide +kernel
private theorem sub_4375 : window 4375 25 := by decide +kernel
private theorem sub_4400 : window 4400 25 := by decide +kernel
private theorem sub_4425 : window 4425 25 := by decide +kernel
private theorem sub_4450 : window 4450 25 := by decide +kernel
private theorem sub_4475 : window 4475 25 := by decide +kernel

theorem sweep_17 : window 4250 250 :=
  (window.add (window.add (window.add sub_4250 sub_4275) (window.add sub_4300 (window.add sub_4325 sub_4350))) (window.add (window.add sub_4375 sub_4400) (window.add sub_4425 (window.add sub_4450 sub_4475))))

end A211384Band18
#print axioms A211384Band18.sweep_17
