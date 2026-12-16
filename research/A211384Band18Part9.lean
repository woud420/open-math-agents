import A211384Band18Sweep

/-!
# Kernel check of the packed inequalities on indices from 27000 through 29999
-/
namespace A211384Band18
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_2250 : window 2250 25 := by decide +kernel
private theorem sub_2275 : window 2275 25 := by decide +kernel
private theorem sub_2300 : window 2300 25 := by decide +kernel
private theorem sub_2325 : window 2325 25 := by decide +kernel
private theorem sub_2350 : window 2350 25 := by decide +kernel
private theorem sub_2375 : window 2375 25 := by decide +kernel
private theorem sub_2400 : window 2400 25 := by decide +kernel
private theorem sub_2425 : window 2425 25 := by decide +kernel
private theorem sub_2450 : window 2450 25 := by decide +kernel
private theorem sub_2475 : window 2475 25 := by decide +kernel

theorem sweep_9 : window 2250 250 :=
  (window.add (window.add (window.add sub_2250 sub_2275) (window.add sub_2300 (window.add sub_2325 sub_2350))) (window.add (window.add sub_2375 sub_2400) (window.add sub_2425 (window.add sub_2450 sub_2475))))

end A211384Band18
#print axioms A211384Band18.sweep_9
