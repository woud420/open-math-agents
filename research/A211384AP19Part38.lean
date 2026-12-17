import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 285000 through 292499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_9500 : window 9500 5 := by decide +kernel
private theorem sub_9505 : window 9505 5 := by decide +kernel
private theorem sub_9510 : window 9510 5 := by decide +kernel
private theorem sub_9515 : window 9515 5 := by decide +kernel
private theorem sub_9520 : window 9520 5 := by decide +kernel
private theorem sub_9525 : window 9525 5 := by decide +kernel
private theorem sub_9530 : window 9530 5 := by decide +kernel
private theorem sub_9535 : window 9535 5 := by decide +kernel
private theorem sub_9540 : window 9540 5 := by decide +kernel
private theorem sub_9545 : window 9545 5 := by decide +kernel
private theorem sub_9550 : window 9550 5 := by decide +kernel
private theorem sub_9555 : window 9555 5 := by decide +kernel
private theorem sub_9560 : window 9560 5 := by decide +kernel
private theorem sub_9565 : window 9565 5 := by decide +kernel
private theorem sub_9570 : window 9570 5 := by decide +kernel
private theorem sub_9575 : window 9575 5 := by decide +kernel
private theorem sub_9580 : window 9580 5 := by decide +kernel
private theorem sub_9585 : window 9585 5 := by decide +kernel
private theorem sub_9590 : window 9590 5 := by decide +kernel
private theorem sub_9595 : window 9595 5 := by decide +kernel
private theorem sub_9600 : window 9600 5 := by decide +kernel
private theorem sub_9605 : window 9605 5 := by decide +kernel
private theorem sub_9610 : window 9610 5 := by decide +kernel
private theorem sub_9615 : window 9615 5 := by decide +kernel
private theorem sub_9620 : window 9620 5 := by decide +kernel
private theorem sub_9625 : window 9625 5 := by decide +kernel
private theorem sub_9630 : window 9630 5 := by decide +kernel
private theorem sub_9635 : window 9635 5 := by decide +kernel
private theorem sub_9640 : window 9640 5 := by decide +kernel
private theorem sub_9645 : window 9645 5 := by decide +kernel
private theorem sub_9650 : window 9650 5 := by decide +kernel
private theorem sub_9655 : window 9655 5 := by decide +kernel
private theorem sub_9660 : window 9660 5 := by decide +kernel
private theorem sub_9665 : window 9665 5 := by decide +kernel
private theorem sub_9670 : window 9670 5 := by decide +kernel
private theorem sub_9675 : window 9675 5 := by decide +kernel
private theorem sub_9680 : window 9680 5 := by decide +kernel
private theorem sub_9685 : window 9685 5 := by decide +kernel
private theorem sub_9690 : window 9690 5 := by decide +kernel
private theorem sub_9695 : window 9695 5 := by decide +kernel
private theorem sub_9700 : window 9700 5 := by decide +kernel
private theorem sub_9705 : window 9705 5 := by decide +kernel
private theorem sub_9710 : window 9710 5 := by decide +kernel
private theorem sub_9715 : window 9715 5 := by decide +kernel
private theorem sub_9720 : window 9720 5 := by decide +kernel
private theorem sub_9725 : window 9725 5 := by decide +kernel
private theorem sub_9730 : window 9730 5 := by decide +kernel
private theorem sub_9735 : window 9735 5 := by decide +kernel
private theorem sub_9740 : window 9740 5 := by decide +kernel
private theorem sub_9745 : window 9745 5 := by decide +kernel

theorem sweep_38 : window 9500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_9500 (window.add sub_9505 sub_9510))
    (window.add sub_9515 (window.add sub_9520 sub_9525)))
    (window.add (window.add sub_9530 (window.add sub_9535 sub_9540))
    (window.add sub_9545 (window.add sub_9550 sub_9555))))
    (window.add (window.add (window.add sub_9560 (window.add sub_9565 sub_9570))
    (window.add sub_9575 (window.add sub_9580 sub_9585)))
    (window.add (window.add sub_9590 (window.add sub_9595 sub_9600))
    (window.add (window.add sub_9605 sub_9610)
    (window.add sub_9615 sub_9620)))))
    (window.add (window.add (window.add (window.add sub_9625 (window.add sub_9630 sub_9635))
    (window.add sub_9640 (window.add sub_9645 sub_9650)))
    (window.add (window.add sub_9655 (window.add sub_9660 sub_9665))
    (window.add sub_9670 (window.add sub_9675 sub_9680))))
    (window.add (window.add (window.add sub_9685 (window.add sub_9690 sub_9695))
    (window.add sub_9700 (window.add sub_9705 sub_9710)))
    (window.add (window.add sub_9715 (window.add sub_9720 sub_9725))
    (window.add (window.add sub_9730 sub_9735)
    (window.add sub_9740 sub_9745))))))

end A211384AP19
#print axioms A211384AP19.sweep_38
