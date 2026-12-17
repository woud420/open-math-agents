import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 2103936 through 2196095
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_5479 : window 5479 8 1988700000 := by decide +kernel
private theorem piece_5487 : window 5487 8 1988700000 := by decide +kernel
private theorem piece_5495 : window 5495 8 1988700000 := by decide +kernel
private theorem piece_5503 : window 5503 8 1988700000 := by decide +kernel
private theorem piece_5511 : window 5511 8 1988700000 := by decide +kernel
private theorem piece_5519 : window 5519 8 1988700000 := by decide +kernel
private theorem piece_5527 : window 5527 8 1988700000 := by decide +kernel
private theorem piece_5535 : window 5535 8 1988700000 := by decide +kernel
private theorem piece_5543 : window 5543 8 1988700000 := by decide +kernel
private theorem piece_5551 : window 5551 8 1988700000 := by decide +kernel
private theorem piece_5559 : window 5559 8 1988700000 := by decide +kernel
private theorem piece_5567 : window 5567 8 1988700000 := by decide +kernel
private theorem piece_5575 : window 5575 8 1988700000 := by decide +kernel
private theorem piece_5583 : window 5583 8 1988700000 := by decide +kernel
private theorem piece_5591 : window 5591 8 1988700000 := by decide +kernel
private theorem piece_5599 : window 5599 8 1988700000 := by decide +kernel
private theorem piece_5607 : window 5607 8 1988700000 := by decide +kernel
private theorem piece_5615 : window 5615 8 1988700000 := by decide +kernel
private theorem piece_5623 : window 5623 8 1988700000 := by decide +kernel
private theorem piece_5631 : window 5631 8 1988700000 := by decide +kernel
private theorem piece_5639 : window 5639 8 1988700000 := by decide +kernel
private theorem piece_5647 : window 5647 8 1988700000 := by decide +kernel
private theorem piece_5655 : window 5655 8 1988700000 := by decide +kernel
private theorem piece_5663 : window 5663 8 1988700000 := by decide +kernel
private theorem piece_5671 : window 5671 8 1988700000 := by decide +kernel
private theorem piece_5679 : window 5679 8 1988700000 := by decide +kernel
private theorem piece_5687 : window 5687 8 1988700000 := by decide +kernel
private theorem piece_5695 : window 5695 8 1988700000 := by decide +kernel
private theorem piece_5703 : window 5703 8 1988700000 := by decide +kernel
private theorem piece_5711 : window 5711 8 1988700000 := by decide +kernel

theorem strip_5479 : window 5479 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_5479 (window.add piece_5487 piece_5495))
    (window.add (window.add piece_5503 piece_5511)
    (window.add piece_5519 piece_5527)))
    (window.add (window.add (window.add piece_5535 piece_5543)
    (window.add piece_5551 piece_5559))
    (window.add (window.add piece_5567 piece_5575)
    (window.add piece_5583 piece_5591))))
    (window.add (window.add (window.add piece_5599 (window.add piece_5607 piece_5615))
    (window.add (window.add piece_5623 piece_5631)
    (window.add piece_5639 piece_5647)))
    (window.add (window.add (window.add piece_5655 piece_5663)
    (window.add piece_5671 piece_5679))
    (window.add (window.add piece_5687 piece_5695)
    (window.add piece_5703 piece_5711)))))

end A211384Bit19
#print axioms A211384Bit19.strip_5479
