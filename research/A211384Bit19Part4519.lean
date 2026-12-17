import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 1735296 through 1827455
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_4519 : window 4519 8 1988700000 := by decide +kernel
private theorem piece_4527 : window 4527 8 1988700000 := by decide +kernel
private theorem piece_4535 : window 4535 8 1988700000 := by decide +kernel
private theorem piece_4543 : window 4543 8 1988700000 := by decide +kernel
private theorem piece_4551 : window 4551 8 1988700000 := by decide +kernel
private theorem piece_4559 : window 4559 8 1988700000 := by decide +kernel
private theorem piece_4567 : window 4567 8 1988700000 := by decide +kernel
private theorem piece_4575 : window 4575 8 1988700000 := by decide +kernel
private theorem piece_4583 : window 4583 8 1988700000 := by decide +kernel
private theorem piece_4591 : window 4591 8 1988700000 := by decide +kernel
private theorem piece_4599 : window 4599 8 1988700000 := by decide +kernel
private theorem piece_4607 : window 4607 8 1988700000 := by decide +kernel
private theorem piece_4615 : window 4615 8 1988700000 := by decide +kernel
private theorem piece_4623 : window 4623 8 1988700000 := by decide +kernel
private theorem piece_4631 : window 4631 8 1988700000 := by decide +kernel
private theorem piece_4639 : window 4639 8 1988700000 := by decide +kernel
private theorem piece_4647 : window 4647 8 1988700000 := by decide +kernel
private theorem piece_4655 : window 4655 8 1988700000 := by decide +kernel
private theorem piece_4663 : window 4663 8 1988700000 := by decide +kernel
private theorem piece_4671 : window 4671 8 1988700000 := by decide +kernel
private theorem piece_4679 : window 4679 8 1988700000 := by decide +kernel
private theorem piece_4687 : window 4687 8 1988700000 := by decide +kernel
private theorem piece_4695 : window 4695 8 1988700000 := by decide +kernel
private theorem piece_4703 : window 4703 8 1988700000 := by decide +kernel
private theorem piece_4711 : window 4711 8 1988700000 := by decide +kernel
private theorem piece_4719 : window 4719 8 1988700000 := by decide +kernel
private theorem piece_4727 : window 4727 8 1988700000 := by decide +kernel
private theorem piece_4735 : window 4735 8 1988700000 := by decide +kernel
private theorem piece_4743 : window 4743 8 1988700000 := by decide +kernel
private theorem piece_4751 : window 4751 8 1988700000 := by decide +kernel

theorem strip_4519 : window 4519 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_4519 (window.add piece_4527 piece_4535))
    (window.add (window.add piece_4543 piece_4551)
    (window.add piece_4559 piece_4567)))
    (window.add (window.add (window.add piece_4575 piece_4583)
    (window.add piece_4591 piece_4599))
    (window.add (window.add piece_4607 piece_4615)
    (window.add piece_4623 piece_4631))))
    (window.add (window.add (window.add piece_4639 (window.add piece_4647 piece_4655))
    (window.add (window.add piece_4663 piece_4671)
    (window.add piece_4679 piece_4687)))
    (window.add (window.add (window.add piece_4695 piece_4703)
    (window.add piece_4711 piece_4719))
    (window.add (window.add piece_4727 piece_4735)
    (window.add piece_4743 piece_4751)))))

end A211384Bit19
#print axioms A211384Bit19.strip_4519
