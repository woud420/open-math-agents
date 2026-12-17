import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 38400 through 41471
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_100 : window 100 8 875500000 := by decide +kernel

theorem strip_100 : window 100 8 875500000 :=
  piece_100

end A211384Bit19
#print axioms A211384Bit19.strip_100
