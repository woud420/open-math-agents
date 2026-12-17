import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 75000 through 82499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_2500 : window 2500 5 := by decide +kernel
private theorem sub_2505 : window 2505 5 := by decide +kernel
private theorem sub_2510 : window 2510 5 := by decide +kernel
private theorem sub_2515 : window 2515 5 := by decide +kernel
private theorem sub_2520 : window 2520 5 := by decide +kernel
private theorem sub_2525 : window 2525 5 := by decide +kernel
private theorem sub_2530 : window 2530 5 := by decide +kernel
private theorem sub_2535 : window 2535 5 := by decide +kernel
private theorem sub_2540 : window 2540 5 := by decide +kernel
private theorem sub_2545 : window 2545 5 := by decide +kernel
private theorem sub_2550 : window 2550 5 := by decide +kernel
private theorem sub_2555 : window 2555 5 := by decide +kernel
private theorem sub_2560 : window 2560 5 := by decide +kernel
private theorem sub_2565 : window 2565 5 := by decide +kernel
private theorem sub_2570 : window 2570 5 := by decide +kernel
private theorem sub_2575 : window 2575 5 := by decide +kernel
private theorem sub_2580 : window 2580 5 := by decide +kernel
private theorem sub_2585 : window 2585 5 := by decide +kernel
private theorem sub_2590 : window 2590 5 := by decide +kernel
private theorem sub_2595 : window 2595 5 := by decide +kernel
private theorem sub_2600 : window 2600 5 := by decide +kernel
private theorem sub_2605 : window 2605 5 := by decide +kernel
private theorem sub_2610 : window 2610 5 := by decide +kernel
private theorem sub_2615 : window 2615 5 := by decide +kernel
private theorem sub_2620 : window 2620 5 := by decide +kernel
private theorem sub_2625 : window 2625 5 := by decide +kernel
private theorem sub_2630 : window 2630 5 := by decide +kernel
private theorem sub_2635 : window 2635 5 := by decide +kernel
private theorem sub_2640 : window 2640 5 := by decide +kernel
private theorem sub_2645 : window 2645 5 := by decide +kernel
private theorem sub_2650 : window 2650 5 := by decide +kernel
private theorem sub_2655 : window 2655 5 := by decide +kernel
private theorem sub_2660 : window 2660 5 := by decide +kernel
private theorem sub_2665 : window 2665 5 := by decide +kernel
private theorem sub_2670 : window 2670 5 := by decide +kernel
private theorem sub_2675 : window 2675 5 := by decide +kernel
private theorem sub_2680 : window 2680 5 := by decide +kernel
private theorem sub_2685 : window 2685 5 := by decide +kernel
private theorem sub_2690 : window 2690 5 := by decide +kernel
private theorem sub_2695 : window 2695 5 := by decide +kernel
private theorem sub_2700 : window 2700 5 := by decide +kernel
private theorem sub_2705 : window 2705 5 := by decide +kernel
private theorem sub_2710 : window 2710 5 := by decide +kernel
private theorem sub_2715 : window 2715 5 := by decide +kernel
private theorem sub_2720 : window 2720 5 := by decide +kernel
private theorem sub_2725 : window 2725 5 := by decide +kernel
private theorem sub_2730 : window 2730 5 := by decide +kernel
private theorem sub_2735 : window 2735 5 := by decide +kernel
private theorem sub_2740 : window 2740 5 := by decide +kernel
private theorem sub_2745 : window 2745 5 := by decide +kernel

theorem sweep_10 : window 2500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_2500 (window.add sub_2505 sub_2510))
    (window.add sub_2515 (window.add sub_2520 sub_2525)))
    (window.add (window.add sub_2530 (window.add sub_2535 sub_2540))
    (window.add sub_2545 (window.add sub_2550 sub_2555))))
    (window.add (window.add (window.add sub_2560 (window.add sub_2565 sub_2570))
    (window.add sub_2575 (window.add sub_2580 sub_2585)))
    (window.add (window.add sub_2590 (window.add sub_2595 sub_2600))
    (window.add (window.add sub_2605 sub_2610)
    (window.add sub_2615 sub_2620)))))
    (window.add (window.add (window.add (window.add sub_2625 (window.add sub_2630 sub_2635))
    (window.add sub_2640 (window.add sub_2645 sub_2650)))
    (window.add (window.add sub_2655 (window.add sub_2660 sub_2665))
    (window.add sub_2670 (window.add sub_2675 sub_2680))))
    (window.add (window.add (window.add sub_2685 (window.add sub_2690 sub_2695))
    (window.add sub_2700 (window.add sub_2705 sub_2710)))
    (window.add (window.add sub_2715 (window.add sub_2720 sub_2725))
    (window.add (window.add sub_2730 sub_2735)
    (window.add sub_2740 sub_2745))))))

end A211384AP19
#print axioms A211384AP19.sweep_10
