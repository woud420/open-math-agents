import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 15000 through 22499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_500 : window 500 5 := by decide +kernel
private theorem sub_505 : window 505 5 := by decide +kernel
private theorem sub_510 : window 510 5 := by decide +kernel
private theorem sub_515 : window 515 5 := by decide +kernel
private theorem sub_520 : window 520 5 := by decide +kernel
private theorem sub_525 : window 525 5 := by decide +kernel
private theorem sub_530 : window 530 5 := by decide +kernel
private theorem sub_535 : window 535 5 := by decide +kernel
private theorem sub_540 : window 540 5 := by decide +kernel
private theorem sub_545 : window 545 5 := by decide +kernel
private theorem sub_550 : window 550 5 := by decide +kernel
private theorem sub_555 : window 555 5 := by decide +kernel
private theorem sub_560 : window 560 5 := by decide +kernel
private theorem sub_565 : window 565 5 := by decide +kernel
private theorem sub_570 : window 570 5 := by decide +kernel
private theorem sub_575 : window 575 5 := by decide +kernel
private theorem sub_580 : window 580 5 := by decide +kernel
private theorem sub_585 : window 585 5 := by decide +kernel
private theorem sub_590 : window 590 5 := by decide +kernel
private theorem sub_595 : window 595 5 := by decide +kernel
private theorem sub_600 : window 600 5 := by decide +kernel
private theorem sub_605 : window 605 5 := by decide +kernel
private theorem sub_610 : window 610 5 := by decide +kernel
private theorem sub_615 : window 615 5 := by decide +kernel
private theorem sub_620 : window 620 5 := by decide +kernel
private theorem sub_625 : window 625 5 := by decide +kernel
private theorem sub_630 : window 630 5 := by decide +kernel
private theorem sub_635 : window 635 5 := by decide +kernel
private theorem sub_640 : window 640 5 := by decide +kernel
private theorem sub_645 : window 645 5 := by decide +kernel
private theorem sub_650 : window 650 5 := by decide +kernel
private theorem sub_655 : window 655 5 := by decide +kernel
private theorem sub_660 : window 660 5 := by decide +kernel
private theorem sub_665 : window 665 5 := by decide +kernel
private theorem sub_670 : window 670 5 := by decide +kernel
private theorem sub_675 : window 675 5 := by decide +kernel
private theorem sub_680 : window 680 5 := by decide +kernel
private theorem sub_685 : window 685 5 := by decide +kernel
private theorem sub_690 : window 690 5 := by decide +kernel
private theorem sub_695 : window 695 5 := by decide +kernel
private theorem sub_700 : window 700 5 := by decide +kernel
private theorem sub_705 : window 705 5 := by decide +kernel
private theorem sub_710 : window 710 5 := by decide +kernel
private theorem sub_715 : window 715 5 := by decide +kernel
private theorem sub_720 : window 720 5 := by decide +kernel
private theorem sub_725 : window 725 5 := by decide +kernel
private theorem sub_730 : window 730 5 := by decide +kernel
private theorem sub_735 : window 735 5 := by decide +kernel
private theorem sub_740 : window 740 5 := by decide +kernel
private theorem sub_745 : window 745 5 := by decide +kernel

theorem sweep_2 : window 500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_500 (window.add sub_505 sub_510))
    (window.add sub_515 (window.add sub_520 sub_525)))
    (window.add (window.add sub_530 (window.add sub_535 sub_540))
    (window.add sub_545 (window.add sub_550 sub_555))))
    (window.add (window.add (window.add sub_560 (window.add sub_565 sub_570))
    (window.add sub_575 (window.add sub_580 sub_585)))
    (window.add (window.add sub_590 (window.add sub_595 sub_600))
    (window.add (window.add sub_605 sub_610)
    (window.add sub_615 sub_620)))))
    (window.add (window.add (window.add (window.add sub_625 (window.add sub_630 sub_635))
    (window.add sub_640 (window.add sub_645 sub_650)))
    (window.add (window.add sub_655 (window.add sub_660 sub_665))
    (window.add sub_670 (window.add sub_675 sub_680))))
    (window.add (window.add (window.add sub_685 (window.add sub_690 sub_695))
    (window.add sub_700 (window.add sub_705 sub_710)))
    (window.add (window.add sub_715 (window.add sub_720 sub_725))
    (window.add (window.add sub_730 sub_735)
    (window.add sub_740 sub_745))))))

end A211384AP19
#print axioms A211384AP19.sweep_2
