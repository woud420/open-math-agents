import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 41472 through 57983
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_108 : window 108 8 1097100000 := by decide +kernel
private theorem piece_116 : window 116 8 1097100000 := by decide +kernel
private theorem piece_124 : window 124 8 1097100000 := by decide +kernel
private theorem piece_132 : window 132 8 1097100000 := by decide +kernel
private theorem piece_140 : window 140 8 1097100000 := by decide +kernel
private theorem piece_148 : window 148 3 1097100000 := by decide +kernel

theorem strip_108 : window 108 43 1097100000 :=
  (window.add (window.add piece_108 (window.add piece_116 piece_124))
    (window.add piece_132 (window.add piece_140 piece_148)))

end A211384Bit19
#print axioms A211384Bit19.strip_108
