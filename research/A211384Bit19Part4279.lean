import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 1643136 through 1735295
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_4279 : window 4279 8 1988700000 := by decide +kernel
private theorem piece_4287 : window 4287 8 1988700000 := by decide +kernel
private theorem piece_4295 : window 4295 8 1988700000 := by decide +kernel
private theorem piece_4303 : window 4303 8 1988700000 := by decide +kernel
private theorem piece_4311 : window 4311 8 1988700000 := by decide +kernel
private theorem piece_4319 : window 4319 8 1988700000 := by decide +kernel
private theorem piece_4327 : window 4327 8 1988700000 := by decide +kernel
private theorem piece_4335 : window 4335 8 1988700000 := by decide +kernel
private theorem piece_4343 : window 4343 8 1988700000 := by decide +kernel
private theorem piece_4351 : window 4351 8 1988700000 := by decide +kernel
private theorem piece_4359 : window 4359 8 1988700000 := by decide +kernel
private theorem piece_4367 : window 4367 8 1988700000 := by decide +kernel
private theorem piece_4375 : window 4375 8 1988700000 := by decide +kernel
private theorem piece_4383 : window 4383 8 1988700000 := by decide +kernel
private theorem piece_4391 : window 4391 8 1988700000 := by decide +kernel
private theorem piece_4399 : window 4399 8 1988700000 := by decide +kernel
private theorem piece_4407 : window 4407 8 1988700000 := by decide +kernel
private theorem piece_4415 : window 4415 8 1988700000 := by decide +kernel
private theorem piece_4423 : window 4423 8 1988700000 := by decide +kernel
private theorem piece_4431 : window 4431 8 1988700000 := by decide +kernel
private theorem piece_4439 : window 4439 8 1988700000 := by decide +kernel
private theorem piece_4447 : window 4447 8 1988700000 := by decide +kernel
private theorem piece_4455 : window 4455 8 1988700000 := by decide +kernel
private theorem piece_4463 : window 4463 8 1988700000 := by decide +kernel
private theorem piece_4471 : window 4471 8 1988700000 := by decide +kernel
private theorem piece_4479 : window 4479 8 1988700000 := by decide +kernel
private theorem piece_4487 : window 4487 8 1988700000 := by decide +kernel
private theorem piece_4495 : window 4495 8 1988700000 := by decide +kernel
private theorem piece_4503 : window 4503 8 1988700000 := by decide +kernel
private theorem piece_4511 : window 4511 8 1988700000 := by decide +kernel

theorem strip_4279 : window 4279 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_4279 (window.add piece_4287 piece_4295))
    (window.add (window.add piece_4303 piece_4311)
    (window.add piece_4319 piece_4327)))
    (window.add (window.add (window.add piece_4335 piece_4343)
    (window.add piece_4351 piece_4359))
    (window.add (window.add piece_4367 piece_4375)
    (window.add piece_4383 piece_4391))))
    (window.add (window.add (window.add piece_4399 (window.add piece_4407 piece_4415))
    (window.add (window.add piece_4423 piece_4431)
    (window.add piece_4439 piece_4447)))
    (window.add (window.add (window.add piece_4455 piece_4463)
    (window.add piece_4471 piece_4479))
    (window.add (window.add piece_4487 piece_4495)
    (window.add piece_4503 piece_4511)))))

end A211384Bit19
#print axioms A211384Bit19.strip_4279
