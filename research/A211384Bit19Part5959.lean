import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 2288256 through 2303999
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_5959 : window 5959 8 1988700000 := by decide +kernel
private theorem piece_5967 : window 5967 8 1988700000 := by decide +kernel
private theorem piece_5975 : window 5975 8 1988700000 := by decide +kernel
private theorem piece_5983 : window 5983 8 1988700000 := by decide +kernel
private theorem piece_5991 : window 5991 8 1988700000 := by decide +kernel
private theorem piece_5999 : window 5999 1 1988700000 := by decide +kernel

theorem strip_5959 : window 5959 41 1988700000 :=
  (window.add (window.add piece_5959 (window.add piece_5967 piece_5975))
    (window.add piece_5983 (window.add piece_5991 piece_5999)))

end A211384Bit19
#print axioms A211384Bit19.strip_5959
