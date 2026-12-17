import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 315000 through 322499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_10500 : window 10500 5 := by decide +kernel
private theorem sub_10505 : window 10505 5 := by decide +kernel
private theorem sub_10510 : window 10510 5 := by decide +kernel
private theorem sub_10515 : window 10515 5 := by decide +kernel
private theorem sub_10520 : window 10520 5 := by decide +kernel
private theorem sub_10525 : window 10525 5 := by decide +kernel
private theorem sub_10530 : window 10530 5 := by decide +kernel
private theorem sub_10535 : window 10535 5 := by decide +kernel
private theorem sub_10540 : window 10540 5 := by decide +kernel
private theorem sub_10545 : window 10545 5 := by decide +kernel
private theorem sub_10550 : window 10550 5 := by decide +kernel
private theorem sub_10555 : window 10555 5 := by decide +kernel
private theorem sub_10560 : window 10560 5 := by decide +kernel
private theorem sub_10565 : window 10565 5 := by decide +kernel
private theorem sub_10570 : window 10570 5 := by decide +kernel
private theorem sub_10575 : window 10575 5 := by decide +kernel
private theorem sub_10580 : window 10580 5 := by decide +kernel
private theorem sub_10585 : window 10585 5 := by decide +kernel
private theorem sub_10590 : window 10590 5 := by decide +kernel
private theorem sub_10595 : window 10595 5 := by decide +kernel
private theorem sub_10600 : window 10600 5 := by decide +kernel
private theorem sub_10605 : window 10605 5 := by decide +kernel
private theorem sub_10610 : window 10610 5 := by decide +kernel
private theorem sub_10615 : window 10615 5 := by decide +kernel
private theorem sub_10620 : window 10620 5 := by decide +kernel
private theorem sub_10625 : window 10625 5 := by decide +kernel
private theorem sub_10630 : window 10630 5 := by decide +kernel
private theorem sub_10635 : window 10635 5 := by decide +kernel
private theorem sub_10640 : window 10640 5 := by decide +kernel
private theorem sub_10645 : window 10645 5 := by decide +kernel
private theorem sub_10650 : window 10650 5 := by decide +kernel
private theorem sub_10655 : window 10655 5 := by decide +kernel
private theorem sub_10660 : window 10660 5 := by decide +kernel
private theorem sub_10665 : window 10665 5 := by decide +kernel
private theorem sub_10670 : window 10670 5 := by decide +kernel
private theorem sub_10675 : window 10675 5 := by decide +kernel
private theorem sub_10680 : window 10680 5 := by decide +kernel
private theorem sub_10685 : window 10685 5 := by decide +kernel
private theorem sub_10690 : window 10690 5 := by decide +kernel
private theorem sub_10695 : window 10695 5 := by decide +kernel
private theorem sub_10700 : window 10700 5 := by decide +kernel
private theorem sub_10705 : window 10705 5 := by decide +kernel
private theorem sub_10710 : window 10710 5 := by decide +kernel
private theorem sub_10715 : window 10715 5 := by decide +kernel
private theorem sub_10720 : window 10720 5 := by decide +kernel
private theorem sub_10725 : window 10725 5 := by decide +kernel
private theorem sub_10730 : window 10730 5 := by decide +kernel
private theorem sub_10735 : window 10735 5 := by decide +kernel
private theorem sub_10740 : window 10740 5 := by decide +kernel
private theorem sub_10745 : window 10745 5 := by decide +kernel

theorem sweep_42 : window 10500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_10500 (window.add sub_10505 sub_10510))
    (window.add sub_10515 (window.add sub_10520 sub_10525)))
    (window.add (window.add sub_10530 (window.add sub_10535 sub_10540))
    (window.add sub_10545 (window.add sub_10550 sub_10555))))
    (window.add (window.add (window.add sub_10560 (window.add sub_10565 sub_10570))
    (window.add sub_10575 (window.add sub_10580 sub_10585)))
    (window.add (window.add sub_10590 (window.add sub_10595 sub_10600))
    (window.add (window.add sub_10605 sub_10610)
    (window.add sub_10615 sub_10620)))))
    (window.add (window.add (window.add (window.add sub_10625 (window.add sub_10630 sub_10635))
    (window.add sub_10640 (window.add sub_10645 sub_10650)))
    (window.add (window.add sub_10655 (window.add sub_10660 sub_10665))
    (window.add sub_10670 (window.add sub_10675 sub_10680))))
    (window.add (window.add (window.add sub_10685 (window.add sub_10690 sub_10695))
    (window.add sub_10700 (window.add sub_10705 sub_10710)))
    (window.add (window.add sub_10715 (window.add sub_10720 sub_10725))
    (window.add (window.add sub_10730 sub_10735)
    (window.add sub_10740 sub_10745))))))

end A211384AP19
#print axioms A211384AP19.sweep_42
