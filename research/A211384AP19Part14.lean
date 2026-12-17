import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 105000 through 112499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_3500 : window 3500 5 := by decide +kernel
private theorem sub_3505 : window 3505 5 := by decide +kernel
private theorem sub_3510 : window 3510 5 := by decide +kernel
private theorem sub_3515 : window 3515 5 := by decide +kernel
private theorem sub_3520 : window 3520 5 := by decide +kernel
private theorem sub_3525 : window 3525 5 := by decide +kernel
private theorem sub_3530 : window 3530 5 := by decide +kernel
private theorem sub_3535 : window 3535 5 := by decide +kernel
private theorem sub_3540 : window 3540 5 := by decide +kernel
private theorem sub_3545 : window 3545 5 := by decide +kernel
private theorem sub_3550 : window 3550 5 := by decide +kernel
private theorem sub_3555 : window 3555 5 := by decide +kernel
private theorem sub_3560 : window 3560 5 := by decide +kernel
private theorem sub_3565 : window 3565 5 := by decide +kernel
private theorem sub_3570 : window 3570 5 := by decide +kernel
private theorem sub_3575 : window 3575 5 := by decide +kernel
private theorem sub_3580 : window 3580 5 := by decide +kernel
private theorem sub_3585 : window 3585 5 := by decide +kernel
private theorem sub_3590 : window 3590 5 := by decide +kernel
private theorem sub_3595 : window 3595 5 := by decide +kernel
private theorem sub_3600 : window 3600 5 := by decide +kernel
private theorem sub_3605 : window 3605 5 := by decide +kernel
private theorem sub_3610 : window 3610 5 := by decide +kernel
private theorem sub_3615 : window 3615 5 := by decide +kernel
private theorem sub_3620 : window 3620 5 := by decide +kernel
private theorem sub_3625 : window 3625 5 := by decide +kernel
private theorem sub_3630 : window 3630 5 := by decide +kernel
private theorem sub_3635 : window 3635 5 := by decide +kernel
private theorem sub_3640 : window 3640 5 := by decide +kernel
private theorem sub_3645 : window 3645 5 := by decide +kernel
private theorem sub_3650 : window 3650 5 := by decide +kernel
private theorem sub_3655 : window 3655 5 := by decide +kernel
private theorem sub_3660 : window 3660 5 := by decide +kernel
private theorem sub_3665 : window 3665 5 := by decide +kernel
private theorem sub_3670 : window 3670 5 := by decide +kernel
private theorem sub_3675 : window 3675 5 := by decide +kernel
private theorem sub_3680 : window 3680 5 := by decide +kernel
private theorem sub_3685 : window 3685 5 := by decide +kernel
private theorem sub_3690 : window 3690 5 := by decide +kernel
private theorem sub_3695 : window 3695 5 := by decide +kernel
private theorem sub_3700 : window 3700 5 := by decide +kernel
private theorem sub_3705 : window 3705 5 := by decide +kernel
private theorem sub_3710 : window 3710 5 := by decide +kernel
private theorem sub_3715 : window 3715 5 := by decide +kernel
private theorem sub_3720 : window 3720 5 := by decide +kernel
private theorem sub_3725 : window 3725 5 := by decide +kernel
private theorem sub_3730 : window 3730 5 := by decide +kernel
private theorem sub_3735 : window 3735 5 := by decide +kernel
private theorem sub_3740 : window 3740 5 := by decide +kernel
private theorem sub_3745 : window 3745 5 := by decide +kernel

theorem sweep_14 : window 3500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_3500 (window.add sub_3505 sub_3510))
    (window.add sub_3515 (window.add sub_3520 sub_3525)))
    (window.add (window.add sub_3530 (window.add sub_3535 sub_3540))
    (window.add sub_3545 (window.add sub_3550 sub_3555))))
    (window.add (window.add (window.add sub_3560 (window.add sub_3565 sub_3570))
    (window.add sub_3575 (window.add sub_3580 sub_3585)))
    (window.add (window.add sub_3590 (window.add sub_3595 sub_3600))
    (window.add (window.add sub_3605 sub_3610)
    (window.add sub_3615 sub_3620)))))
    (window.add (window.add (window.add (window.add sub_3625 (window.add sub_3630 sub_3635))
    (window.add sub_3640 (window.add sub_3645 sub_3650)))
    (window.add (window.add sub_3655 (window.add sub_3660 sub_3665))
    (window.add sub_3670 (window.add sub_3675 sub_3680))))
    (window.add (window.add (window.add sub_3685 (window.add sub_3690 sub_3695))
    (window.add sub_3700 (window.add sub_3705 sub_3710)))
    (window.add (window.add sub_3715 (window.add sub_3720 sub_3725))
    (window.add (window.add sub_3730 sub_3735)
    (window.add sub_3740 sub_3745))))))

end A211384AP19
#print axioms A211384AP19.sweep_14
