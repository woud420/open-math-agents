import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 165000 through 172499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_5500 : window 5500 5 := by decide +kernel
private theorem sub_5505 : window 5505 5 := by decide +kernel
private theorem sub_5510 : window 5510 5 := by decide +kernel
private theorem sub_5515 : window 5515 5 := by decide +kernel
private theorem sub_5520 : window 5520 5 := by decide +kernel
private theorem sub_5525 : window 5525 5 := by decide +kernel
private theorem sub_5530 : window 5530 5 := by decide +kernel
private theorem sub_5535 : window 5535 5 := by decide +kernel
private theorem sub_5540 : window 5540 5 := by decide +kernel
private theorem sub_5545 : window 5545 5 := by decide +kernel
private theorem sub_5550 : window 5550 5 := by decide +kernel
private theorem sub_5555 : window 5555 5 := by decide +kernel
private theorem sub_5560 : window 5560 5 := by decide +kernel
private theorem sub_5565 : window 5565 5 := by decide +kernel
private theorem sub_5570 : window 5570 5 := by decide +kernel
private theorem sub_5575 : window 5575 5 := by decide +kernel
private theorem sub_5580 : window 5580 5 := by decide +kernel
private theorem sub_5585 : window 5585 5 := by decide +kernel
private theorem sub_5590 : window 5590 5 := by decide +kernel
private theorem sub_5595 : window 5595 5 := by decide +kernel
private theorem sub_5600 : window 5600 5 := by decide +kernel
private theorem sub_5605 : window 5605 5 := by decide +kernel
private theorem sub_5610 : window 5610 5 := by decide +kernel
private theorem sub_5615 : window 5615 5 := by decide +kernel
private theorem sub_5620 : window 5620 5 := by decide +kernel
private theorem sub_5625 : window 5625 5 := by decide +kernel
private theorem sub_5630 : window 5630 5 := by decide +kernel
private theorem sub_5635 : window 5635 5 := by decide +kernel
private theorem sub_5640 : window 5640 5 := by decide +kernel
private theorem sub_5645 : window 5645 5 := by decide +kernel
private theorem sub_5650 : window 5650 5 := by decide +kernel
private theorem sub_5655 : window 5655 5 := by decide +kernel
private theorem sub_5660 : window 5660 5 := by decide +kernel
private theorem sub_5665 : window 5665 5 := by decide +kernel
private theorem sub_5670 : window 5670 5 := by decide +kernel
private theorem sub_5675 : window 5675 5 := by decide +kernel
private theorem sub_5680 : window 5680 5 := by decide +kernel
private theorem sub_5685 : window 5685 5 := by decide +kernel
private theorem sub_5690 : window 5690 5 := by decide +kernel
private theorem sub_5695 : window 5695 5 := by decide +kernel
private theorem sub_5700 : window 5700 5 := by decide +kernel
private theorem sub_5705 : window 5705 5 := by decide +kernel
private theorem sub_5710 : window 5710 5 := by decide +kernel
private theorem sub_5715 : window 5715 5 := by decide +kernel
private theorem sub_5720 : window 5720 5 := by decide +kernel
private theorem sub_5725 : window 5725 5 := by decide +kernel
private theorem sub_5730 : window 5730 5 := by decide +kernel
private theorem sub_5735 : window 5735 5 := by decide +kernel
private theorem sub_5740 : window 5740 5 := by decide +kernel
private theorem sub_5745 : window 5745 5 := by decide +kernel

theorem sweep_22 : window 5500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_5500 (window.add sub_5505 sub_5510))
    (window.add sub_5515 (window.add sub_5520 sub_5525)))
    (window.add (window.add sub_5530 (window.add sub_5535 sub_5540))
    (window.add sub_5545 (window.add sub_5550 sub_5555))))
    (window.add (window.add (window.add sub_5560 (window.add sub_5565 sub_5570))
    (window.add sub_5575 (window.add sub_5580 sub_5585)))
    (window.add (window.add sub_5590 (window.add sub_5595 sub_5600))
    (window.add (window.add sub_5605 sub_5610)
    (window.add sub_5615 sub_5620)))))
    (window.add (window.add (window.add (window.add sub_5625 (window.add sub_5630 sub_5635))
    (window.add sub_5640 (window.add sub_5645 sub_5650)))
    (window.add (window.add sub_5655 (window.add sub_5660 sub_5665))
    (window.add sub_5670 (window.add sub_5675 sub_5680))))
    (window.add (window.add (window.add sub_5685 (window.add sub_5690 sub_5695))
    (window.add sub_5700 (window.add sub_5705 sub_5710)))
    (window.add (window.add sub_5715 (window.add sub_5720 sub_5725))
    (window.add (window.add sub_5730 sub_5735)
    (window.add sub_5740 sub_5745))))))

end A211384AP19
#print axioms A211384AP19.sweep_22
