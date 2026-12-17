import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 57984 through 112127
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_151 : window 151 8 1249200000 := by decide +kernel
private theorem piece_159 : window 159 8 1249200000 := by decide +kernel
private theorem piece_167 : window 167 8 1249200000 := by decide +kernel
private theorem piece_175 : window 175 8 1249200000 := by decide +kernel
private theorem piece_183 : window 183 8 1249200000 := by decide +kernel
private theorem piece_191 : window 191 8 1249200000 := by decide +kernel
private theorem piece_199 : window 199 8 1249200000 := by decide +kernel
private theorem piece_207 : window 207 8 1249200000 := by decide +kernel
private theorem piece_215 : window 215 8 1249200000 := by decide +kernel
private theorem piece_223 : window 223 8 1249200000 := by decide +kernel
private theorem piece_231 : window 231 8 1249200000 := by decide +kernel
private theorem piece_239 : window 239 8 1249200000 := by decide +kernel
private theorem piece_247 : window 247 8 1249200000 := by decide +kernel
private theorem piece_255 : window 255 8 1249200000 := by decide +kernel
private theorem piece_263 : window 263 8 1249200000 := by decide +kernel
private theorem piece_271 : window 271 8 1249200000 := by decide +kernel
private theorem piece_279 : window 279 8 1249200000 := by decide +kernel
private theorem piece_287 : window 287 5 1249200000 := by decide +kernel

theorem strip_151 : window 151 141 1249200000 :=
  (window.add (window.add (window.add (window.add piece_151 piece_159)
    (window.add piece_167 piece_175))
    (window.add (window.add piece_183 piece_191)
    (window.add piece_199 (window.add piece_207 piece_215))))
    (window.add (window.add (window.add piece_223 piece_231)
    (window.add piece_239 piece_247))
    (window.add (window.add piece_255 piece_263)
    (window.add piece_271 (window.add piece_279 piece_287)))))

end A211384Bit19
#print axioms A211384Bit19.strip_151
