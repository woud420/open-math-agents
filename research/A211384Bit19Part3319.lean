import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 1274496 through 1366655
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_3319 : window 3319 8 1988700000 := by decide +kernel
private theorem piece_3327 : window 3327 8 1988700000 := by decide +kernel
private theorem piece_3335 : window 3335 8 1988700000 := by decide +kernel
private theorem piece_3343 : window 3343 8 1988700000 := by decide +kernel
private theorem piece_3351 : window 3351 8 1988700000 := by decide +kernel
private theorem piece_3359 : window 3359 8 1988700000 := by decide +kernel
private theorem piece_3367 : window 3367 8 1988700000 := by decide +kernel
private theorem piece_3375 : window 3375 8 1988700000 := by decide +kernel
private theorem piece_3383 : window 3383 8 1988700000 := by decide +kernel
private theorem piece_3391 : window 3391 8 1988700000 := by decide +kernel
private theorem piece_3399 : window 3399 8 1988700000 := by decide +kernel
private theorem piece_3407 : window 3407 8 1988700000 := by decide +kernel
private theorem piece_3415 : window 3415 8 1988700000 := by decide +kernel
private theorem piece_3423 : window 3423 8 1988700000 := by decide +kernel
private theorem piece_3431 : window 3431 8 1988700000 := by decide +kernel
private theorem piece_3439 : window 3439 8 1988700000 := by decide +kernel
private theorem piece_3447 : window 3447 8 1988700000 := by decide +kernel
private theorem piece_3455 : window 3455 8 1988700000 := by decide +kernel
private theorem piece_3463 : window 3463 8 1988700000 := by decide +kernel
private theorem piece_3471 : window 3471 8 1988700000 := by decide +kernel
private theorem piece_3479 : window 3479 8 1988700000 := by decide +kernel
private theorem piece_3487 : window 3487 8 1988700000 := by decide +kernel
private theorem piece_3495 : window 3495 8 1988700000 := by decide +kernel
private theorem piece_3503 : window 3503 8 1988700000 := by decide +kernel
private theorem piece_3511 : window 3511 8 1988700000 := by decide +kernel
private theorem piece_3519 : window 3519 8 1988700000 := by decide +kernel
private theorem piece_3527 : window 3527 8 1988700000 := by decide +kernel
private theorem piece_3535 : window 3535 8 1988700000 := by decide +kernel
private theorem piece_3543 : window 3543 8 1988700000 := by decide +kernel
private theorem piece_3551 : window 3551 8 1988700000 := by decide +kernel

theorem strip_3319 : window 3319 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_3319 (window.add piece_3327 piece_3335))
    (window.add (window.add piece_3343 piece_3351)
    (window.add piece_3359 piece_3367)))
    (window.add (window.add (window.add piece_3375 piece_3383)
    (window.add piece_3391 piece_3399))
    (window.add (window.add piece_3407 piece_3415)
    (window.add piece_3423 piece_3431))))
    (window.add (window.add (window.add piece_3439 (window.add piece_3447 piece_3455))
    (window.add (window.add piece_3463 piece_3471)
    (window.add piece_3479 piece_3487)))
    (window.add (window.add (window.add piece_3495 piece_3503)
    (window.add piece_3511 piece_3519))
    (window.add (window.add piece_3527 piece_3535)
    (window.add piece_3543 piece_3551)))))

end A211384Bit19
#print axioms A211384Bit19.strip_3319
