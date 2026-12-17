import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 375000 through 382499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_12500 : window 12500 5 := by decide +kernel
private theorem sub_12505 : window 12505 5 := by decide +kernel
private theorem sub_12510 : window 12510 5 := by decide +kernel
private theorem sub_12515 : window 12515 5 := by decide +kernel
private theorem sub_12520 : window 12520 5 := by decide +kernel
private theorem sub_12525 : window 12525 5 := by decide +kernel
private theorem sub_12530 : window 12530 5 := by decide +kernel
private theorem sub_12535 : window 12535 5 := by decide +kernel
private theorem sub_12540 : window 12540 5 := by decide +kernel
private theorem sub_12545 : window 12545 5 := by decide +kernel
private theorem sub_12550 : window 12550 5 := by decide +kernel
private theorem sub_12555 : window 12555 5 := by decide +kernel
private theorem sub_12560 : window 12560 5 := by decide +kernel
private theorem sub_12565 : window 12565 5 := by decide +kernel
private theorem sub_12570 : window 12570 5 := by decide +kernel
private theorem sub_12575 : window 12575 5 := by decide +kernel
private theorem sub_12580 : window 12580 5 := by decide +kernel
private theorem sub_12585 : window 12585 5 := by decide +kernel
private theorem sub_12590 : window 12590 5 := by decide +kernel
private theorem sub_12595 : window 12595 5 := by decide +kernel
private theorem sub_12600 : window 12600 5 := by decide +kernel
private theorem sub_12605 : window 12605 5 := by decide +kernel
private theorem sub_12610 : window 12610 5 := by decide +kernel
private theorem sub_12615 : window 12615 5 := by decide +kernel
private theorem sub_12620 : window 12620 5 := by decide +kernel
private theorem sub_12625 : window 12625 5 := by decide +kernel
private theorem sub_12630 : window 12630 5 := by decide +kernel
private theorem sub_12635 : window 12635 5 := by decide +kernel
private theorem sub_12640 : window 12640 5 := by decide +kernel
private theorem sub_12645 : window 12645 5 := by decide +kernel
private theorem sub_12650 : window 12650 5 := by decide +kernel
private theorem sub_12655 : window 12655 5 := by decide +kernel
private theorem sub_12660 : window 12660 5 := by decide +kernel
private theorem sub_12665 : window 12665 5 := by decide +kernel
private theorem sub_12670 : window 12670 5 := by decide +kernel
private theorem sub_12675 : window 12675 5 := by decide +kernel
private theorem sub_12680 : window 12680 5 := by decide +kernel
private theorem sub_12685 : window 12685 5 := by decide +kernel
private theorem sub_12690 : window 12690 5 := by decide +kernel
private theorem sub_12695 : window 12695 5 := by decide +kernel
private theorem sub_12700 : window 12700 5 := by decide +kernel
private theorem sub_12705 : window 12705 5 := by decide +kernel
private theorem sub_12710 : window 12710 5 := by decide +kernel
private theorem sub_12715 : window 12715 5 := by decide +kernel
private theorem sub_12720 : window 12720 5 := by decide +kernel
private theorem sub_12725 : window 12725 5 := by decide +kernel
private theorem sub_12730 : window 12730 5 := by decide +kernel
private theorem sub_12735 : window 12735 5 := by decide +kernel
private theorem sub_12740 : window 12740 5 := by decide +kernel
private theorem sub_12745 : window 12745 5 := by decide +kernel

theorem sweep_50 : window 12500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_12500 (window.add sub_12505 sub_12510))
    (window.add sub_12515 (window.add sub_12520 sub_12525)))
    (window.add (window.add sub_12530 (window.add sub_12535 sub_12540))
    (window.add sub_12545 (window.add sub_12550 sub_12555))))
    (window.add (window.add (window.add sub_12560 (window.add sub_12565 sub_12570))
    (window.add sub_12575 (window.add sub_12580 sub_12585)))
    (window.add (window.add sub_12590 (window.add sub_12595 sub_12600))
    (window.add (window.add sub_12605 sub_12610)
    (window.add sub_12615 sub_12620)))))
    (window.add (window.add (window.add (window.add sub_12625 (window.add sub_12630 sub_12635))
    (window.add sub_12640 (window.add sub_12645 sub_12650)))
    (window.add (window.add sub_12655 (window.add sub_12660 sub_12665))
    (window.add sub_12670 (window.add sub_12675 sub_12680))))
    (window.add (window.add (window.add sub_12685 (window.add sub_12690 sub_12695))
    (window.add sub_12700 (window.add sub_12705 sub_12710)))
    (window.add (window.add sub_12715 (window.add sub_12720 sub_12725))
    (window.add (window.add sub_12730 sub_12735)
    (window.add sub_12740 sub_12745))))))

end A211384AP19
#print axioms A211384AP19.sweep_50
