import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 345000 through 352499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_11500 : window 11500 5 := by decide +kernel
private theorem sub_11505 : window 11505 5 := by decide +kernel
private theorem sub_11510 : window 11510 5 := by decide +kernel
private theorem sub_11515 : window 11515 5 := by decide +kernel
private theorem sub_11520 : window 11520 5 := by decide +kernel
private theorem sub_11525 : window 11525 5 := by decide +kernel
private theorem sub_11530 : window 11530 5 := by decide +kernel
private theorem sub_11535 : window 11535 5 := by decide +kernel
private theorem sub_11540 : window 11540 5 := by decide +kernel
private theorem sub_11545 : window 11545 5 := by decide +kernel
private theorem sub_11550 : window 11550 5 := by decide +kernel
private theorem sub_11555 : window 11555 5 := by decide +kernel
private theorem sub_11560 : window 11560 5 := by decide +kernel
private theorem sub_11565 : window 11565 5 := by decide +kernel
private theorem sub_11570 : window 11570 5 := by decide +kernel
private theorem sub_11575 : window 11575 5 := by decide +kernel
private theorem sub_11580 : window 11580 5 := by decide +kernel
private theorem sub_11585 : window 11585 5 := by decide +kernel
private theorem sub_11590 : window 11590 5 := by decide +kernel
private theorem sub_11595 : window 11595 5 := by decide +kernel
private theorem sub_11600 : window 11600 5 := by decide +kernel
private theorem sub_11605 : window 11605 5 := by decide +kernel
private theorem sub_11610 : window 11610 5 := by decide +kernel
private theorem sub_11615 : window 11615 5 := by decide +kernel
private theorem sub_11620 : window 11620 5 := by decide +kernel
private theorem sub_11625 : window 11625 5 := by decide +kernel
private theorem sub_11630 : window 11630 5 := by decide +kernel
private theorem sub_11635 : window 11635 5 := by decide +kernel
private theorem sub_11640 : window 11640 5 := by decide +kernel
private theorem sub_11645 : window 11645 5 := by decide +kernel
private theorem sub_11650 : window 11650 5 := by decide +kernel
private theorem sub_11655 : window 11655 5 := by decide +kernel
private theorem sub_11660 : window 11660 5 := by decide +kernel
private theorem sub_11665 : window 11665 5 := by decide +kernel
private theorem sub_11670 : window 11670 5 := by decide +kernel
private theorem sub_11675 : window 11675 5 := by decide +kernel
private theorem sub_11680 : window 11680 5 := by decide +kernel
private theorem sub_11685 : window 11685 5 := by decide +kernel
private theorem sub_11690 : window 11690 5 := by decide +kernel
private theorem sub_11695 : window 11695 5 := by decide +kernel
private theorem sub_11700 : window 11700 5 := by decide +kernel
private theorem sub_11705 : window 11705 5 := by decide +kernel
private theorem sub_11710 : window 11710 5 := by decide +kernel
private theorem sub_11715 : window 11715 5 := by decide +kernel
private theorem sub_11720 : window 11720 5 := by decide +kernel
private theorem sub_11725 : window 11725 5 := by decide +kernel
private theorem sub_11730 : window 11730 5 := by decide +kernel
private theorem sub_11735 : window 11735 5 := by decide +kernel
private theorem sub_11740 : window 11740 5 := by decide +kernel
private theorem sub_11745 : window 11745 5 := by decide +kernel

theorem sweep_46 : window 11500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_11500 (window.add sub_11505 sub_11510))
    (window.add sub_11515 (window.add sub_11520 sub_11525)))
    (window.add (window.add sub_11530 (window.add sub_11535 sub_11540))
    (window.add sub_11545 (window.add sub_11550 sub_11555))))
    (window.add (window.add (window.add sub_11560 (window.add sub_11565 sub_11570))
    (window.add sub_11575 (window.add sub_11580 sub_11585)))
    (window.add (window.add sub_11590 (window.add sub_11595 sub_11600))
    (window.add (window.add sub_11605 sub_11610)
    (window.add sub_11615 sub_11620)))))
    (window.add (window.add (window.add (window.add sub_11625 (window.add sub_11630 sub_11635))
    (window.add sub_11640 (window.add sub_11645 sub_11650)))
    (window.add (window.add sub_11655 (window.add sub_11660 sub_11665))
    (window.add sub_11670 (window.add sub_11675 sub_11680))))
    (window.add (window.add (window.add sub_11685 (window.add sub_11690 sub_11695))
    (window.add sub_11700 (window.add sub_11705 sub_11710)))
    (window.add (window.add sub_11715 (window.add sub_11720 sub_11725))
    (window.add (window.add sub_11730 sub_11735)
    (window.add sub_11740 sub_11745))))))

end A211384AP19
#print axioms A211384AP19.sweep_46
