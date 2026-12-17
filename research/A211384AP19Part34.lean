import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 255000 through 262499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_8500 : window 8500 5 := by decide +kernel
private theorem sub_8505 : window 8505 5 := by decide +kernel
private theorem sub_8510 : window 8510 5 := by decide +kernel
private theorem sub_8515 : window 8515 5 := by decide +kernel
private theorem sub_8520 : window 8520 5 := by decide +kernel
private theorem sub_8525 : window 8525 5 := by decide +kernel
private theorem sub_8530 : window 8530 5 := by decide +kernel
private theorem sub_8535 : window 8535 5 := by decide +kernel
private theorem sub_8540 : window 8540 5 := by decide +kernel
private theorem sub_8545 : window 8545 5 := by decide +kernel
private theorem sub_8550 : window 8550 5 := by decide +kernel
private theorem sub_8555 : window 8555 5 := by decide +kernel
private theorem sub_8560 : window 8560 5 := by decide +kernel
private theorem sub_8565 : window 8565 5 := by decide +kernel
private theorem sub_8570 : window 8570 5 := by decide +kernel
private theorem sub_8575 : window 8575 5 := by decide +kernel
private theorem sub_8580 : window 8580 5 := by decide +kernel
private theorem sub_8585 : window 8585 5 := by decide +kernel
private theorem sub_8590 : window 8590 5 := by decide +kernel
private theorem sub_8595 : window 8595 5 := by decide +kernel
private theorem sub_8600 : window 8600 5 := by decide +kernel
private theorem sub_8605 : window 8605 5 := by decide +kernel
private theorem sub_8610 : window 8610 5 := by decide +kernel
private theorem sub_8615 : window 8615 5 := by decide +kernel
private theorem sub_8620 : window 8620 5 := by decide +kernel
private theorem sub_8625 : window 8625 5 := by decide +kernel
private theorem sub_8630 : window 8630 5 := by decide +kernel
private theorem sub_8635 : window 8635 5 := by decide +kernel
private theorem sub_8640 : window 8640 5 := by decide +kernel
private theorem sub_8645 : window 8645 5 := by decide +kernel
private theorem sub_8650 : window 8650 5 := by decide +kernel
private theorem sub_8655 : window 8655 5 := by decide +kernel
private theorem sub_8660 : window 8660 5 := by decide +kernel
private theorem sub_8665 : window 8665 5 := by decide +kernel
private theorem sub_8670 : window 8670 5 := by decide +kernel
private theorem sub_8675 : window 8675 5 := by decide +kernel
private theorem sub_8680 : window 8680 5 := by decide +kernel
private theorem sub_8685 : window 8685 5 := by decide +kernel
private theorem sub_8690 : window 8690 5 := by decide +kernel
private theorem sub_8695 : window 8695 5 := by decide +kernel
private theorem sub_8700 : window 8700 5 := by decide +kernel
private theorem sub_8705 : window 8705 5 := by decide +kernel
private theorem sub_8710 : window 8710 5 := by decide +kernel
private theorem sub_8715 : window 8715 5 := by decide +kernel
private theorem sub_8720 : window 8720 5 := by decide +kernel
private theorem sub_8725 : window 8725 5 := by decide +kernel
private theorem sub_8730 : window 8730 5 := by decide +kernel
private theorem sub_8735 : window 8735 5 := by decide +kernel
private theorem sub_8740 : window 8740 5 := by decide +kernel
private theorem sub_8745 : window 8745 5 := by decide +kernel

theorem sweep_34 : window 8500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_8500 (window.add sub_8505 sub_8510))
    (window.add sub_8515 (window.add sub_8520 sub_8525)))
    (window.add (window.add sub_8530 (window.add sub_8535 sub_8540))
    (window.add sub_8545 (window.add sub_8550 sub_8555))))
    (window.add (window.add (window.add sub_8560 (window.add sub_8565 sub_8570))
    (window.add sub_8575 (window.add sub_8580 sub_8585)))
    (window.add (window.add sub_8590 (window.add sub_8595 sub_8600))
    (window.add (window.add sub_8605 sub_8610)
    (window.add sub_8615 sub_8620)))))
    (window.add (window.add (window.add (window.add sub_8625 (window.add sub_8630 sub_8635))
    (window.add sub_8640 (window.add sub_8645 sub_8650)))
    (window.add (window.add sub_8655 (window.add sub_8660 sub_8665))
    (window.add sub_8670 (window.add sub_8675 sub_8680))))
    (window.add (window.add (window.add sub_8685 (window.add sub_8690 sub_8695))
    (window.add sub_8700 (window.add sub_8705 sub_8710)))
    (window.add (window.add sub_8715 (window.add sub_8720 sub_8725))
    (window.add (window.add sub_8730 sub_8735)
    (window.add sub_8740 sub_8745))))))

end A211384AP19
#print axioms A211384AP19.sweep_34
