import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 135000 through 142499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_4500 : window 4500 5 := by decide +kernel
private theorem sub_4505 : window 4505 5 := by decide +kernel
private theorem sub_4510 : window 4510 5 := by decide +kernel
private theorem sub_4515 : window 4515 5 := by decide +kernel
private theorem sub_4520 : window 4520 5 := by decide +kernel
private theorem sub_4525 : window 4525 5 := by decide +kernel
private theorem sub_4530 : window 4530 5 := by decide +kernel
private theorem sub_4535 : window 4535 5 := by decide +kernel
private theorem sub_4540 : window 4540 5 := by decide +kernel
private theorem sub_4545 : window 4545 5 := by decide +kernel
private theorem sub_4550 : window 4550 5 := by decide +kernel
private theorem sub_4555 : window 4555 5 := by decide +kernel
private theorem sub_4560 : window 4560 5 := by decide +kernel
private theorem sub_4565 : window 4565 5 := by decide +kernel
private theorem sub_4570 : window 4570 5 := by decide +kernel
private theorem sub_4575 : window 4575 5 := by decide +kernel
private theorem sub_4580 : window 4580 5 := by decide +kernel
private theorem sub_4585 : window 4585 5 := by decide +kernel
private theorem sub_4590 : window 4590 5 := by decide +kernel
private theorem sub_4595 : window 4595 5 := by decide +kernel
private theorem sub_4600 : window 4600 5 := by decide +kernel
private theorem sub_4605 : window 4605 5 := by decide +kernel
private theorem sub_4610 : window 4610 5 := by decide +kernel
private theorem sub_4615 : window 4615 5 := by decide +kernel
private theorem sub_4620 : window 4620 5 := by decide +kernel
private theorem sub_4625 : window 4625 5 := by decide +kernel
private theorem sub_4630 : window 4630 5 := by decide +kernel
private theorem sub_4635 : window 4635 5 := by decide +kernel
private theorem sub_4640 : window 4640 5 := by decide +kernel
private theorem sub_4645 : window 4645 5 := by decide +kernel
private theorem sub_4650 : window 4650 5 := by decide +kernel
private theorem sub_4655 : window 4655 5 := by decide +kernel
private theorem sub_4660 : window 4660 5 := by decide +kernel
private theorem sub_4665 : window 4665 5 := by decide +kernel
private theorem sub_4670 : window 4670 5 := by decide +kernel
private theorem sub_4675 : window 4675 5 := by decide +kernel
private theorem sub_4680 : window 4680 5 := by decide +kernel
private theorem sub_4685 : window 4685 5 := by decide +kernel
private theorem sub_4690 : window 4690 5 := by decide +kernel
private theorem sub_4695 : window 4695 5 := by decide +kernel
private theorem sub_4700 : window 4700 5 := by decide +kernel
private theorem sub_4705 : window 4705 5 := by decide +kernel
private theorem sub_4710 : window 4710 5 := by decide +kernel
private theorem sub_4715 : window 4715 5 := by decide +kernel
private theorem sub_4720 : window 4720 5 := by decide +kernel
private theorem sub_4725 : window 4725 5 := by decide +kernel
private theorem sub_4730 : window 4730 5 := by decide +kernel
private theorem sub_4735 : window 4735 5 := by decide +kernel
private theorem sub_4740 : window 4740 5 := by decide +kernel
private theorem sub_4745 : window 4745 5 := by decide +kernel

theorem sweep_18 : window 4500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_4500 (window.add sub_4505 sub_4510))
    (window.add sub_4515 (window.add sub_4520 sub_4525)))
    (window.add (window.add sub_4530 (window.add sub_4535 sub_4540))
    (window.add sub_4545 (window.add sub_4550 sub_4555))))
    (window.add (window.add (window.add sub_4560 (window.add sub_4565 sub_4570))
    (window.add sub_4575 (window.add sub_4580 sub_4585)))
    (window.add (window.add sub_4590 (window.add sub_4595 sub_4600))
    (window.add (window.add sub_4605 sub_4610)
    (window.add sub_4615 sub_4620)))))
    (window.add (window.add (window.add (window.add sub_4625 (window.add sub_4630 sub_4635))
    (window.add sub_4640 (window.add sub_4645 sub_4650)))
    (window.add (window.add sub_4655 (window.add sub_4660 sub_4665))
    (window.add sub_4670 (window.add sub_4675 sub_4680))))
    (window.add (window.add (window.add sub_4685 (window.add sub_4690 sub_4695))
    (window.add sub_4700 (window.add sub_4705 sub_4710)))
    (window.add (window.add sub_4715 (window.add sub_4720 sub_4725))
    (window.add (window.add sub_4730 sub_4735)
    (window.add sub_4740 sub_4745))))))

end A211384AP19
#print axioms A211384AP19.sweep_18
