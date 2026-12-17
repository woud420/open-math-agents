import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 195000 through 202499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_6500 : window 6500 5 := by decide +kernel
private theorem sub_6505 : window 6505 5 := by decide +kernel
private theorem sub_6510 : window 6510 5 := by decide +kernel
private theorem sub_6515 : window 6515 5 := by decide +kernel
private theorem sub_6520 : window 6520 5 := by decide +kernel
private theorem sub_6525 : window 6525 5 := by decide +kernel
private theorem sub_6530 : window 6530 5 := by decide +kernel
private theorem sub_6535 : window 6535 5 := by decide +kernel
private theorem sub_6540 : window 6540 5 := by decide +kernel
private theorem sub_6545 : window 6545 5 := by decide +kernel
private theorem sub_6550 : window 6550 5 := by decide +kernel
private theorem sub_6555 : window 6555 5 := by decide +kernel
private theorem sub_6560 : window 6560 5 := by decide +kernel
private theorem sub_6565 : window 6565 5 := by decide +kernel
private theorem sub_6570 : window 6570 5 := by decide +kernel
private theorem sub_6575 : window 6575 5 := by decide +kernel
private theorem sub_6580 : window 6580 5 := by decide +kernel
private theorem sub_6585 : window 6585 5 := by decide +kernel
private theorem sub_6590 : window 6590 5 := by decide +kernel
private theorem sub_6595 : window 6595 5 := by decide +kernel
private theorem sub_6600 : window 6600 5 := by decide +kernel
private theorem sub_6605 : window 6605 5 := by decide +kernel
private theorem sub_6610 : window 6610 5 := by decide +kernel
private theorem sub_6615 : window 6615 5 := by decide +kernel
private theorem sub_6620 : window 6620 5 := by decide +kernel
private theorem sub_6625 : window 6625 5 := by decide +kernel
private theorem sub_6630 : window 6630 5 := by decide +kernel
private theorem sub_6635 : window 6635 5 := by decide +kernel
private theorem sub_6640 : window 6640 5 := by decide +kernel
private theorem sub_6645 : window 6645 5 := by decide +kernel
private theorem sub_6650 : window 6650 5 := by decide +kernel
private theorem sub_6655 : window 6655 5 := by decide +kernel
private theorem sub_6660 : window 6660 5 := by decide +kernel
private theorem sub_6665 : window 6665 5 := by decide +kernel
private theorem sub_6670 : window 6670 5 := by decide +kernel
private theorem sub_6675 : window 6675 5 := by decide +kernel
private theorem sub_6680 : window 6680 5 := by decide +kernel
private theorem sub_6685 : window 6685 5 := by decide +kernel
private theorem sub_6690 : window 6690 5 := by decide +kernel
private theorem sub_6695 : window 6695 5 := by decide +kernel
private theorem sub_6700 : window 6700 5 := by decide +kernel
private theorem sub_6705 : window 6705 5 := by decide +kernel
private theorem sub_6710 : window 6710 5 := by decide +kernel
private theorem sub_6715 : window 6715 5 := by decide +kernel
private theorem sub_6720 : window 6720 5 := by decide +kernel
private theorem sub_6725 : window 6725 5 := by decide +kernel
private theorem sub_6730 : window 6730 5 := by decide +kernel
private theorem sub_6735 : window 6735 5 := by decide +kernel
private theorem sub_6740 : window 6740 5 := by decide +kernel
private theorem sub_6745 : window 6745 5 := by decide +kernel

theorem sweep_26 : window 6500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_6500 (window.add sub_6505 sub_6510))
    (window.add sub_6515 (window.add sub_6520 sub_6525)))
    (window.add (window.add sub_6530 (window.add sub_6535 sub_6540))
    (window.add sub_6545 (window.add sub_6550 sub_6555))))
    (window.add (window.add (window.add sub_6560 (window.add sub_6565 sub_6570))
    (window.add sub_6575 (window.add sub_6580 sub_6585)))
    (window.add (window.add sub_6590 (window.add sub_6595 sub_6600))
    (window.add (window.add sub_6605 sub_6610)
    (window.add sub_6615 sub_6620)))))
    (window.add (window.add (window.add (window.add sub_6625 (window.add sub_6630 sub_6635))
    (window.add sub_6640 (window.add sub_6645 sub_6650)))
    (window.add (window.add sub_6655 (window.add sub_6660 sub_6665))
    (window.add sub_6670 (window.add sub_6675 sub_6680))))
    (window.add (window.add (window.add sub_6685 (window.add sub_6690 sub_6695))
    (window.add sub_6700 (window.add sub_6705 sub_6710)))
    (window.add (window.add sub_6715 (window.add sub_6720 sub_6725))
    (window.add (window.add sub_6730 sub_6735)
    (window.add sub_6740 sub_6745))))))

end A211384AP19
#print axioms A211384AP19.sweep_26
