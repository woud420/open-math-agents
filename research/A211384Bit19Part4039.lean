import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 1550976 through 1643135
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_4039 : window 4039 8 1988700000 := by decide +kernel
private theorem piece_4047 : window 4047 8 1988700000 := by decide +kernel
private theorem piece_4055 : window 4055 8 1988700000 := by decide +kernel
private theorem piece_4063 : window 4063 8 1988700000 := by decide +kernel
private theorem piece_4071 : window 4071 8 1988700000 := by decide +kernel
private theorem piece_4079 : window 4079 8 1988700000 := by decide +kernel
private theorem piece_4087 : window 4087 8 1988700000 := by decide +kernel
private theorem piece_4095 : window 4095 8 1988700000 := by decide +kernel
private theorem piece_4103 : window 4103 8 1988700000 := by decide +kernel
private theorem piece_4111 : window 4111 8 1988700000 := by decide +kernel
private theorem piece_4119 : window 4119 8 1988700000 := by decide +kernel
private theorem piece_4127 : window 4127 8 1988700000 := by decide +kernel
private theorem piece_4135 : window 4135 8 1988700000 := by decide +kernel
private theorem piece_4143 : window 4143 8 1988700000 := by decide +kernel
private theorem piece_4151 : window 4151 8 1988700000 := by decide +kernel
private theorem piece_4159 : window 4159 8 1988700000 := by decide +kernel
private theorem piece_4167 : window 4167 8 1988700000 := by decide +kernel
private theorem piece_4175 : window 4175 8 1988700000 := by decide +kernel
private theorem piece_4183 : window 4183 8 1988700000 := by decide +kernel
private theorem piece_4191 : window 4191 8 1988700000 := by decide +kernel
private theorem piece_4199 : window 4199 8 1988700000 := by decide +kernel
private theorem piece_4207 : window 4207 8 1988700000 := by decide +kernel
private theorem piece_4215 : window 4215 8 1988700000 := by decide +kernel
private theorem piece_4223 : window 4223 8 1988700000 := by decide +kernel
private theorem piece_4231 : window 4231 8 1988700000 := by decide +kernel
private theorem piece_4239 : window 4239 8 1988700000 := by decide +kernel
private theorem piece_4247 : window 4247 8 1988700000 := by decide +kernel
private theorem piece_4255 : window 4255 8 1988700000 := by decide +kernel
private theorem piece_4263 : window 4263 8 1988700000 := by decide +kernel
private theorem piece_4271 : window 4271 8 1988700000 := by decide +kernel

theorem strip_4039 : window 4039 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_4039 (window.add piece_4047 piece_4055))
    (window.add (window.add piece_4063 piece_4071)
    (window.add piece_4079 piece_4087)))
    (window.add (window.add (window.add piece_4095 piece_4103)
    (window.add piece_4111 piece_4119))
    (window.add (window.add piece_4127 piece_4135)
    (window.add piece_4143 piece_4151))))
    (window.add (window.add (window.add piece_4159 (window.add piece_4167 piece_4175))
    (window.add (window.add piece_4183 piece_4191)
    (window.add piece_4199 piece_4207)))
    (window.add (window.add (window.add piece_4215 piece_4223)
    (window.add piece_4231 piece_4239))
    (window.add (window.add piece_4247 piece_4255)
    (window.add piece_4263 piece_4271)))))

end A211384Bit19
#print axioms A211384Bit19.strip_4039
