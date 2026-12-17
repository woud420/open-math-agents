import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 45000 through 52499
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_1500 : window 1500 5 := by decide +kernel
private theorem sub_1505 : window 1505 5 := by decide +kernel
private theorem sub_1510 : window 1510 5 := by decide +kernel
private theorem sub_1515 : window 1515 5 := by decide +kernel
private theorem sub_1520 : window 1520 5 := by decide +kernel
private theorem sub_1525 : window 1525 5 := by decide +kernel
private theorem sub_1530 : window 1530 5 := by decide +kernel
private theorem sub_1535 : window 1535 5 := by decide +kernel
private theorem sub_1540 : window 1540 5 := by decide +kernel
private theorem sub_1545 : window 1545 5 := by decide +kernel
private theorem sub_1550 : window 1550 5 := by decide +kernel
private theorem sub_1555 : window 1555 5 := by decide +kernel
private theorem sub_1560 : window 1560 5 := by decide +kernel
private theorem sub_1565 : window 1565 5 := by decide +kernel
private theorem sub_1570 : window 1570 5 := by decide +kernel
private theorem sub_1575 : window 1575 5 := by decide +kernel
private theorem sub_1580 : window 1580 5 := by decide +kernel
private theorem sub_1585 : window 1585 5 := by decide +kernel
private theorem sub_1590 : window 1590 5 := by decide +kernel
private theorem sub_1595 : window 1595 5 := by decide +kernel
private theorem sub_1600 : window 1600 5 := by decide +kernel
private theorem sub_1605 : window 1605 5 := by decide +kernel
private theorem sub_1610 : window 1610 5 := by decide +kernel
private theorem sub_1615 : window 1615 5 := by decide +kernel
private theorem sub_1620 : window 1620 5 := by decide +kernel
private theorem sub_1625 : window 1625 5 := by decide +kernel
private theorem sub_1630 : window 1630 5 := by decide +kernel
private theorem sub_1635 : window 1635 5 := by decide +kernel
private theorem sub_1640 : window 1640 5 := by decide +kernel
private theorem sub_1645 : window 1645 5 := by decide +kernel
private theorem sub_1650 : window 1650 5 := by decide +kernel
private theorem sub_1655 : window 1655 5 := by decide +kernel
private theorem sub_1660 : window 1660 5 := by decide +kernel
private theorem sub_1665 : window 1665 5 := by decide +kernel
private theorem sub_1670 : window 1670 5 := by decide +kernel
private theorem sub_1675 : window 1675 5 := by decide +kernel
private theorem sub_1680 : window 1680 5 := by decide +kernel
private theorem sub_1685 : window 1685 5 := by decide +kernel
private theorem sub_1690 : window 1690 5 := by decide +kernel
private theorem sub_1695 : window 1695 5 := by decide +kernel
private theorem sub_1700 : window 1700 5 := by decide +kernel
private theorem sub_1705 : window 1705 5 := by decide +kernel
private theorem sub_1710 : window 1710 5 := by decide +kernel
private theorem sub_1715 : window 1715 5 := by decide +kernel
private theorem sub_1720 : window 1720 5 := by decide +kernel
private theorem sub_1725 : window 1725 5 := by decide +kernel
private theorem sub_1730 : window 1730 5 := by decide +kernel
private theorem sub_1735 : window 1735 5 := by decide +kernel
private theorem sub_1740 : window 1740 5 := by decide +kernel
private theorem sub_1745 : window 1745 5 := by decide +kernel

theorem sweep_6 : window 1500 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_1500 (window.add sub_1505 sub_1510))
    (window.add sub_1515 (window.add sub_1520 sub_1525)))
    (window.add (window.add sub_1530 (window.add sub_1535 sub_1540))
    (window.add sub_1545 (window.add sub_1550 sub_1555))))
    (window.add (window.add (window.add sub_1560 (window.add sub_1565 sub_1570))
    (window.add sub_1575 (window.add sub_1580 sub_1585)))
    (window.add (window.add sub_1590 (window.add sub_1595 sub_1600))
    (window.add (window.add sub_1605 sub_1610)
    (window.add sub_1615 sub_1620)))))
    (window.add (window.add (window.add (window.add sub_1625 (window.add sub_1630 sub_1635))
    (window.add sub_1640 (window.add sub_1645 sub_1650)))
    (window.add (window.add sub_1655 (window.add sub_1660 sub_1665))
    (window.add sub_1670 (window.add sub_1675 sub_1680))))
    (window.add (window.add (window.add sub_1685 (window.add sub_1690 sub_1695))
    (window.add sub_1700 (window.add sub_1705 sub_1710)))
    (window.add (window.add sub_1715 (window.add sub_1720 sub_1725))
    (window.add (window.add sub_1730 sub_1735)
    (window.add sub_1740 sub_1745))))))

end A211384AP19
#print axioms A211384AP19.sweep_6
