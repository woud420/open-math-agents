import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 1182336 through 1274495
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_3079 : window 3079 8 1988700000 := by decide +kernel
private theorem piece_3087 : window 3087 8 1988700000 := by decide +kernel
private theorem piece_3095 : window 3095 8 1988700000 := by decide +kernel
private theorem piece_3103 : window 3103 8 1988700000 := by decide +kernel
private theorem piece_3111 : window 3111 8 1988700000 := by decide +kernel
private theorem piece_3119 : window 3119 8 1988700000 := by decide +kernel
private theorem piece_3127 : window 3127 8 1988700000 := by decide +kernel
private theorem piece_3135 : window 3135 8 1988700000 := by decide +kernel
private theorem piece_3143 : window 3143 8 1988700000 := by decide +kernel
private theorem piece_3151 : window 3151 8 1988700000 := by decide +kernel
private theorem piece_3159 : window 3159 8 1988700000 := by decide +kernel
private theorem piece_3167 : window 3167 8 1988700000 := by decide +kernel
private theorem piece_3175 : window 3175 8 1988700000 := by decide +kernel
private theorem piece_3183 : window 3183 8 1988700000 := by decide +kernel
private theorem piece_3191 : window 3191 8 1988700000 := by decide +kernel
private theorem piece_3199 : window 3199 8 1988700000 := by decide +kernel
private theorem piece_3207 : window 3207 8 1988700000 := by decide +kernel
private theorem piece_3215 : window 3215 8 1988700000 := by decide +kernel
private theorem piece_3223 : window 3223 8 1988700000 := by decide +kernel
private theorem piece_3231 : window 3231 8 1988700000 := by decide +kernel
private theorem piece_3239 : window 3239 8 1988700000 := by decide +kernel
private theorem piece_3247 : window 3247 8 1988700000 := by decide +kernel
private theorem piece_3255 : window 3255 8 1988700000 := by decide +kernel
private theorem piece_3263 : window 3263 8 1988700000 := by decide +kernel
private theorem piece_3271 : window 3271 8 1988700000 := by decide +kernel
private theorem piece_3279 : window 3279 8 1988700000 := by decide +kernel
private theorem piece_3287 : window 3287 8 1988700000 := by decide +kernel
private theorem piece_3295 : window 3295 8 1988700000 := by decide +kernel
private theorem piece_3303 : window 3303 8 1988700000 := by decide +kernel
private theorem piece_3311 : window 3311 8 1988700000 := by decide +kernel

theorem strip_3079 : window 3079 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_3079 (window.add piece_3087 piece_3095))
    (window.add (window.add piece_3103 piece_3111)
    (window.add piece_3119 piece_3127)))
    (window.add (window.add (window.add piece_3135 piece_3143)
    (window.add piece_3151 piece_3159))
    (window.add (window.add piece_3167 piece_3175)
    (window.add piece_3183 piece_3191))))
    (window.add (window.add (window.add piece_3199 (window.add piece_3207 piece_3215))
    (window.add (window.add piece_3223 piece_3231)
    (window.add piece_3239 piece_3247)))
    (window.add (window.add (window.add piece_3255 piece_3263)
    (window.add piece_3271 piece_3279))
    (window.add (window.add piece_3287 piece_3295)
    (window.add piece_3303 piece_3311)))))

end A211384Bit19
#print axioms A211384Bit19.strip_3079
