import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 6000 through 8999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_500 : window 500 25 := by decide +kernel
private theorem sub_525 : window 525 25 := by decide +kernel
private theorem sub_550 : window 550 25 := by decide +kernel
private theorem sub_575 : window 575 25 := by decide +kernel
private theorem sub_600 : window 600 25 := by decide +kernel
private theorem sub_625 : window 625 25 := by decide +kernel
private theorem sub_650 : window 650 25 := by decide +kernel
private theorem sub_675 : window 675 25 := by decide +kernel
private theorem sub_700 : window 700 25 := by decide +kernel
private theorem sub_725 : window 725 25 := by decide +kernel

theorem sweep_2 : window 500 250 :=
  (window.add (window.add (window.add sub_500 sub_525) (window.add sub_550 (window.add sub_575 sub_600))) (window.add (window.add sub_625 sub_650) (window.add sub_675 (window.add sub_700 sub_725))))

end A211384Band18
#print axioms A211384Band18.sweep_2
