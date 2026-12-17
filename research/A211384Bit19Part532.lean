import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 204288 through 296447
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_532 : window 532 8 1624700000 := by decide +kernel
private theorem piece_540 : window 540 8 1624700000 := by decide +kernel
private theorem piece_548 : window 548 8 1624700000 := by decide +kernel
private theorem piece_556 : window 556 8 1624700000 := by decide +kernel
private theorem piece_564 : window 564 8 1624700000 := by decide +kernel
private theorem piece_572 : window 572 8 1624700000 := by decide +kernel
private theorem piece_580 : window 580 8 1624700000 := by decide +kernel
private theorem piece_588 : window 588 8 1624700000 := by decide +kernel
private theorem piece_596 : window 596 8 1624700000 := by decide +kernel
private theorem piece_604 : window 604 8 1624700000 := by decide +kernel
private theorem piece_612 : window 612 8 1624700000 := by decide +kernel
private theorem piece_620 : window 620 8 1624700000 := by decide +kernel
private theorem piece_628 : window 628 8 1624700000 := by decide +kernel
private theorem piece_636 : window 636 8 1624700000 := by decide +kernel
private theorem piece_644 : window 644 8 1624700000 := by decide +kernel
private theorem piece_652 : window 652 8 1624700000 := by decide +kernel
private theorem piece_660 : window 660 8 1624700000 := by decide +kernel
private theorem piece_668 : window 668 8 1624700000 := by decide +kernel
private theorem piece_676 : window 676 8 1624700000 := by decide +kernel
private theorem piece_684 : window 684 8 1624700000 := by decide +kernel
private theorem piece_692 : window 692 8 1624700000 := by decide +kernel
private theorem piece_700 : window 700 8 1624700000 := by decide +kernel
private theorem piece_708 : window 708 8 1624700000 := by decide +kernel
private theorem piece_716 : window 716 8 1624700000 := by decide +kernel
private theorem piece_724 : window 724 8 1624700000 := by decide +kernel
private theorem piece_732 : window 732 8 1624700000 := by decide +kernel
private theorem piece_740 : window 740 8 1624700000 := by decide +kernel
private theorem piece_748 : window 748 8 1624700000 := by decide +kernel
private theorem piece_756 : window 756 8 1624700000 := by decide +kernel
private theorem piece_764 : window 764 8 1624700000 := by decide +kernel

theorem strip_532 : window 532 240 1624700000 :=
  (window.add (window.add (window.add (window.add piece_532 (window.add piece_540 piece_548))
    (window.add (window.add piece_556 piece_564)
    (window.add piece_572 piece_580)))
    (window.add (window.add (window.add piece_588 piece_596)
    (window.add piece_604 piece_612))
    (window.add (window.add piece_620 piece_628)
    (window.add piece_636 piece_644))))
    (window.add (window.add (window.add piece_652 (window.add piece_660 piece_668))
    (window.add (window.add piece_676 piece_684)
    (window.add piece_692 piece_700)))
    (window.add (window.add (window.add piece_708 piece_716)
    (window.add piece_724 piece_732))
    (window.add (window.add piece_740 piece_748)
    (window.add piece_756 piece_764)))))

end A211384Bit19
#print axioms A211384Bit19.strip_532
