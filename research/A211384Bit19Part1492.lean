import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 572928 through 665087
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_1492 : window 1492 8 1624700000 := by decide +kernel
private theorem piece_1500 : window 1500 8 1624700000 := by decide +kernel
private theorem piece_1508 : window 1508 8 1624700000 := by decide +kernel
private theorem piece_1516 : window 1516 8 1624700000 := by decide +kernel
private theorem piece_1524 : window 1524 8 1624700000 := by decide +kernel
private theorem piece_1532 : window 1532 8 1624700000 := by decide +kernel
private theorem piece_1540 : window 1540 8 1624700000 := by decide +kernel
private theorem piece_1548 : window 1548 8 1624700000 := by decide +kernel
private theorem piece_1556 : window 1556 8 1624700000 := by decide +kernel
private theorem piece_1564 : window 1564 8 1624700000 := by decide +kernel
private theorem piece_1572 : window 1572 8 1624700000 := by decide +kernel
private theorem piece_1580 : window 1580 8 1624700000 := by decide +kernel
private theorem piece_1588 : window 1588 8 1624700000 := by decide +kernel
private theorem piece_1596 : window 1596 8 1624700000 := by decide +kernel
private theorem piece_1604 : window 1604 8 1624700000 := by decide +kernel
private theorem piece_1612 : window 1612 8 1624700000 := by decide +kernel
private theorem piece_1620 : window 1620 8 1624700000 := by decide +kernel
private theorem piece_1628 : window 1628 8 1624700000 := by decide +kernel
private theorem piece_1636 : window 1636 8 1624700000 := by decide +kernel
private theorem piece_1644 : window 1644 8 1624700000 := by decide +kernel
private theorem piece_1652 : window 1652 8 1624700000 := by decide +kernel
private theorem piece_1660 : window 1660 8 1624700000 := by decide +kernel
private theorem piece_1668 : window 1668 8 1624700000 := by decide +kernel
private theorem piece_1676 : window 1676 8 1624700000 := by decide +kernel
private theorem piece_1684 : window 1684 8 1624700000 := by decide +kernel
private theorem piece_1692 : window 1692 8 1624700000 := by decide +kernel
private theorem piece_1700 : window 1700 8 1624700000 := by decide +kernel
private theorem piece_1708 : window 1708 8 1624700000 := by decide +kernel
private theorem piece_1716 : window 1716 8 1624700000 := by decide +kernel
private theorem piece_1724 : window 1724 8 1624700000 := by decide +kernel

theorem strip_1492 : window 1492 240 1624700000 :=
  (window.add (window.add (window.add (window.add piece_1492 (window.add piece_1500 piece_1508))
    (window.add (window.add piece_1516 piece_1524)
    (window.add piece_1532 piece_1540)))
    (window.add (window.add (window.add piece_1548 piece_1556)
    (window.add piece_1564 piece_1572))
    (window.add (window.add piece_1580 piece_1588)
    (window.add piece_1596 piece_1604))))
    (window.add (window.add (window.add piece_1612 (window.add piece_1620 piece_1628))
    (window.add (window.add piece_1636 piece_1644)
    (window.add piece_1652 piece_1660)))
    (window.add (window.add (window.add piece_1668 piece_1676)
    (window.add piece_1684 piece_1692))
    (window.add (window.add piece_1700 piece_1708)
    (window.add piece_1716 piece_1724)))))

end A211384Bit19
#print axioms A211384Bit19.strip_1492
