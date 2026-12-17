import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 225000 through 232499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_7500 : window 7500 5 := by decide +kernel
private theorem sub_7505 : window 7505 5 := by decide +kernel
private theorem sub_7510 : window 7510 5 := by decide +kernel
private theorem sub_7515 : window 7515 5 := by decide +kernel
private theorem sub_7520 : window 7520 5 := by decide +kernel
private theorem sub_7525 : window 7525 5 := by decide +kernel
private theorem sub_7530 : window 7530 5 := by decide +kernel
private theorem sub_7535 : window 7535 5 := by decide +kernel
private theorem sub_7540 : window 7540 5 := by decide +kernel
private theorem sub_7545 : window 7545 5 := by decide +kernel
private theorem sub_7550 : window 7550 5 := by decide +kernel
private theorem sub_7555 : window 7555 5 := by decide +kernel
private theorem sub_7560 : window 7560 5 := by decide +kernel
private theorem sub_7565 : window 7565 5 := by decide +kernel
private theorem sub_7570 : window 7570 5 := by decide +kernel
private theorem sub_7575 : window 7575 5 := by decide +kernel
private theorem sub_7580 : window 7580 5 := by decide +kernel
private theorem sub_7585 : window 7585 5 := by decide +kernel
private theorem sub_7590 : window 7590 5 := by decide +kernel
private theorem sub_7595 : window 7595 5 := by decide +kernel
private theorem sub_7600 : window 7600 5 := by decide +kernel
private theorem sub_7605 : window 7605 5 := by decide +kernel
private theorem sub_7610 : window 7610 5 := by decide +kernel
private theorem sub_7615 : window 7615 5 := by decide +kernel
private theorem sub_7620 : window 7620 5 := by decide +kernel
private theorem sub_7625 : window 7625 5 := by decide +kernel
private theorem sub_7630 : window 7630 5 := by decide +kernel
private theorem sub_7635 : window 7635 5 := by decide +kernel
private theorem sub_7640 : window 7640 5 := by decide +kernel
private theorem sub_7645 : window 7645 5 := by decide +kernel
private theorem sub_7650 : window 7650 5 := by decide +kernel
private theorem sub_7655 : window 7655 5 := by decide +kernel
private theorem sub_7660 : window 7660 5 := by decide +kernel
private theorem sub_7665 : window 7665 5 := by decide +kernel
private theorem sub_7670 : window 7670 5 := by decide +kernel
private theorem sub_7675 : window 7675 5 := by decide +kernel
private theorem sub_7680 : window 7680 5 := by decide +kernel
private theorem sub_7685 : window 7685 5 := by decide +kernel
private theorem sub_7690 : window 7690 5 := by decide +kernel
private theorem sub_7695 : window 7695 5 := by decide +kernel
private theorem sub_7700 : window 7700 5 := by decide +kernel
private theorem sub_7705 : window 7705 5 := by decide +kernel
private theorem sub_7710 : window 7710 5 := by decide +kernel
private theorem sub_7715 : window 7715 5 := by decide +kernel
private theorem sub_7720 : window 7720 5 := by decide +kernel
private theorem sub_7725 : window 7725 5 := by decide +kernel
private theorem sub_7730 : window 7730 5 := by decide +kernel
private theorem sub_7735 : window 7735 5 := by decide +kernel
private theorem sub_7740 : window 7740 5 := by decide +kernel
private theorem sub_7745 : window 7745 5 := by decide +kernel

theorem sweep_30 : window 7500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_7500 (window.add sub_7505 sub_7510))
    (window.add sub_7515 (window.add sub_7520 sub_7525)))
    (window.add (window.add sub_7530 (window.add sub_7535 sub_7540))
    (window.add sub_7545 (window.add sub_7550 sub_7555))))
    (window.add (window.add (window.add sub_7560 (window.add sub_7565 sub_7570))
    (window.add sub_7575 (window.add sub_7580 sub_7585)))
    (window.add (window.add sub_7590 (window.add sub_7595 sub_7600))
    (window.add (window.add sub_7605 sub_7610)
    (window.add sub_7615 sub_7620)))))
    (window.add (window.add (window.add (window.add sub_7625 (window.add sub_7630 sub_7635))
    (window.add sub_7640 (window.add sub_7645 sub_7650)))
    (window.add (window.add sub_7655 (window.add sub_7660 sub_7665))
    (window.add sub_7670 (window.add sub_7675 sub_7680))))
    (window.add (window.add (window.add sub_7685 (window.add sub_7690 sub_7695))
    (window.add sub_7700 (window.add sub_7705 sub_7710)))
    (window.add (window.add sub_7715 (window.add sub_7720 sub_7725))
    (window.add (window.add sub_7730 sub_7735)
    (window.add sub_7740 sub_7745))))))

end A211384AP19
#print axioms A211384AP19.sweep_30
