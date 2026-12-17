import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 1919616 through 2011775
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_4999 : window 4999 8 1988700000 := by decide +kernel
private theorem piece_5007 : window 5007 8 1988700000 := by decide +kernel
private theorem piece_5015 : window 5015 8 1988700000 := by decide +kernel
private theorem piece_5023 : window 5023 8 1988700000 := by decide +kernel
private theorem piece_5031 : window 5031 8 1988700000 := by decide +kernel
private theorem piece_5039 : window 5039 8 1988700000 := by decide +kernel
private theorem piece_5047 : window 5047 8 1988700000 := by decide +kernel
private theorem piece_5055 : window 5055 8 1988700000 := by decide +kernel
private theorem piece_5063 : window 5063 8 1988700000 := by decide +kernel
private theorem piece_5071 : window 5071 8 1988700000 := by decide +kernel
private theorem piece_5079 : window 5079 8 1988700000 := by decide +kernel
private theorem piece_5087 : window 5087 8 1988700000 := by decide +kernel
private theorem piece_5095 : window 5095 8 1988700000 := by decide +kernel
private theorem piece_5103 : window 5103 8 1988700000 := by decide +kernel
private theorem piece_5111 : window 5111 8 1988700000 := by decide +kernel
private theorem piece_5119 : window 5119 8 1988700000 := by decide +kernel
private theorem piece_5127 : window 5127 8 1988700000 := by decide +kernel
private theorem piece_5135 : window 5135 8 1988700000 := by decide +kernel
private theorem piece_5143 : window 5143 8 1988700000 := by decide +kernel
private theorem piece_5151 : window 5151 8 1988700000 := by decide +kernel
private theorem piece_5159 : window 5159 8 1988700000 := by decide +kernel
private theorem piece_5167 : window 5167 8 1988700000 := by decide +kernel
private theorem piece_5175 : window 5175 8 1988700000 := by decide +kernel
private theorem piece_5183 : window 5183 8 1988700000 := by decide +kernel
private theorem piece_5191 : window 5191 8 1988700000 := by decide +kernel
private theorem piece_5199 : window 5199 8 1988700000 := by decide +kernel
private theorem piece_5207 : window 5207 8 1988700000 := by decide +kernel
private theorem piece_5215 : window 5215 8 1988700000 := by decide +kernel
private theorem piece_5223 : window 5223 8 1988700000 := by decide +kernel
private theorem piece_5231 : window 5231 8 1988700000 := by decide +kernel

theorem strip_4999 : window 4999 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_4999 (window.add piece_5007 piece_5015))
    (window.add (window.add piece_5023 piece_5031)
    (window.add piece_5039 piece_5047)))
    (window.add (window.add (window.add piece_5055 piece_5063)
    (window.add piece_5071 piece_5079))
    (window.add (window.add piece_5087 piece_5095)
    (window.add piece_5103 piece_5111))))
    (window.add (window.add (window.add piece_5119 (window.add piece_5127 piece_5135))
    (window.add (window.add piece_5143 piece_5151)
    (window.add piece_5159 piece_5167)))
    (window.add (window.add (window.add piece_5175 piece_5183)
    (window.add piece_5191 piece_5199))
    (window.add (window.add piece_5207 piece_5215)
    (window.add piece_5223 piece_5231)))))

end A211384Bit19
#print axioms A211384Bit19.strip_4999
