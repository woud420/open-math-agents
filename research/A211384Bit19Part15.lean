import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 5760 through 38399
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_15 : window 15 8 414500000 := by decide +kernel
private theorem piece_23 : window 23 8 414500000 := by decide +kernel
private theorem piece_31 : window 31 8 414500000 := by decide +kernel
private theorem piece_39 : window 39 8 414500000 := by decide +kernel
private theorem piece_47 : window 47 8 414500000 := by decide +kernel
private theorem piece_55 : window 55 8 414500000 := by decide +kernel
private theorem piece_63 : window 63 8 414500000 := by decide +kernel
private theorem piece_71 : window 71 8 414500000 := by decide +kernel
private theorem piece_79 : window 79 8 414500000 := by decide +kernel
private theorem piece_87 : window 87 8 414500000 := by decide +kernel
private theorem piece_95 : window 95 5 414500000 := by decide +kernel

theorem strip_15 : window 15 85 414500000 :=
  (window.add (window.add (window.add piece_15 piece_23)
    (window.add piece_31 (window.add piece_39 piece_47)))
    (window.add (window.add piece_55 (window.add piece_63 piece_71))
    (window.add piece_79 (window.add piece_87 piece_95))))

end A211384Bit19
#print axioms A211384Bit19.strip_15
