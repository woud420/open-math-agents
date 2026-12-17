import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 2011776 through 2103935
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_5239 : window 5239 8 1988700000 := by decide +kernel
private theorem piece_5247 : window 5247 8 1988700000 := by decide +kernel
private theorem piece_5255 : window 5255 8 1988700000 := by decide +kernel
private theorem piece_5263 : window 5263 8 1988700000 := by decide +kernel
private theorem piece_5271 : window 5271 8 1988700000 := by decide +kernel
private theorem piece_5279 : window 5279 8 1988700000 := by decide +kernel
private theorem piece_5287 : window 5287 8 1988700000 := by decide +kernel
private theorem piece_5295 : window 5295 8 1988700000 := by decide +kernel
private theorem piece_5303 : window 5303 8 1988700000 := by decide +kernel
private theorem piece_5311 : window 5311 8 1988700000 := by decide +kernel
private theorem piece_5319 : window 5319 8 1988700000 := by decide +kernel
private theorem piece_5327 : window 5327 8 1988700000 := by decide +kernel
private theorem piece_5335 : window 5335 8 1988700000 := by decide +kernel
private theorem piece_5343 : window 5343 8 1988700000 := by decide +kernel
private theorem piece_5351 : window 5351 8 1988700000 := by decide +kernel
private theorem piece_5359 : window 5359 8 1988700000 := by decide +kernel
private theorem piece_5367 : window 5367 8 1988700000 := by decide +kernel
private theorem piece_5375 : window 5375 8 1988700000 := by decide +kernel
private theorem piece_5383 : window 5383 8 1988700000 := by decide +kernel
private theorem piece_5391 : window 5391 8 1988700000 := by decide +kernel
private theorem piece_5399 : window 5399 8 1988700000 := by decide +kernel
private theorem piece_5407 : window 5407 8 1988700000 := by decide +kernel
private theorem piece_5415 : window 5415 8 1988700000 := by decide +kernel
private theorem piece_5423 : window 5423 8 1988700000 := by decide +kernel
private theorem piece_5431 : window 5431 8 1988700000 := by decide +kernel
private theorem piece_5439 : window 5439 8 1988700000 := by decide +kernel
private theorem piece_5447 : window 5447 8 1988700000 := by decide +kernel
private theorem piece_5455 : window 5455 8 1988700000 := by decide +kernel
private theorem piece_5463 : window 5463 8 1988700000 := by decide +kernel
private theorem piece_5471 : window 5471 8 1988700000 := by decide +kernel

theorem strip_5239 : window 5239 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_5239 (window.add piece_5247 piece_5255))
    (window.add (window.add piece_5263 piece_5271)
    (window.add piece_5279 piece_5287)))
    (window.add (window.add (window.add piece_5295 piece_5303)
    (window.add piece_5311 piece_5319))
    (window.add (window.add piece_5327 piece_5335)
    (window.add piece_5343 piece_5351))))
    (window.add (window.add (window.add piece_5359 (window.add piece_5367 piece_5375))
    (window.add (window.add piece_5383 piece_5391)
    (window.add piece_5399 piece_5407)))
    (window.add (window.add (window.add piece_5415 piece_5423)
    (window.add piece_5431 piece_5439))
    (window.add (window.add piece_5447 piece_5455)
    (window.add piece_5463 piece_5471)))))

end A211384Bit19
#print axioms A211384Bit19.strip_5239
