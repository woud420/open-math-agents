import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 112128 through 204287
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_292 : window 292 8 1624700000 := by decide +kernel
private theorem piece_300 : window 300 8 1624700000 := by decide +kernel
private theorem piece_308 : window 308 8 1624700000 := by decide +kernel
private theorem piece_316 : window 316 8 1624700000 := by decide +kernel
private theorem piece_324 : window 324 8 1624700000 := by decide +kernel
private theorem piece_332 : window 332 8 1624700000 := by decide +kernel
private theorem piece_340 : window 340 8 1624700000 := by decide +kernel
private theorem piece_348 : window 348 8 1624700000 := by decide +kernel
private theorem piece_356 : window 356 8 1624700000 := by decide +kernel
private theorem piece_364 : window 364 8 1624700000 := by decide +kernel
private theorem piece_372 : window 372 8 1624700000 := by decide +kernel
private theorem piece_380 : window 380 8 1624700000 := by decide +kernel
private theorem piece_388 : window 388 8 1624700000 := by decide +kernel
private theorem piece_396 : window 396 8 1624700000 := by decide +kernel
private theorem piece_404 : window 404 8 1624700000 := by decide +kernel
private theorem piece_412 : window 412 8 1624700000 := by decide +kernel
private theorem piece_420 : window 420 8 1624700000 := by decide +kernel
private theorem piece_428 : window 428 8 1624700000 := by decide +kernel
private theorem piece_436 : window 436 8 1624700000 := by decide +kernel
private theorem piece_444 : window 444 8 1624700000 := by decide +kernel
private theorem piece_452 : window 452 8 1624700000 := by decide +kernel
private theorem piece_460 : window 460 8 1624700000 := by decide +kernel
private theorem piece_468 : window 468 8 1624700000 := by decide +kernel
private theorem piece_476 : window 476 8 1624700000 := by decide +kernel
private theorem piece_484 : window 484 8 1624700000 := by decide +kernel
private theorem piece_492 : window 492 8 1624700000 := by decide +kernel
private theorem piece_500 : window 500 8 1624700000 := by decide +kernel
private theorem piece_508 : window 508 8 1624700000 := by decide +kernel
private theorem piece_516 : window 516 8 1624700000 := by decide +kernel
private theorem piece_524 : window 524 8 1624700000 := by decide +kernel

theorem strip_292 : window 292 240 1624700000 :=
  (window.add (window.add (window.add (window.add piece_292 (window.add piece_300 piece_308))
    (window.add (window.add piece_316 piece_324)
    (window.add piece_332 piece_340)))
    (window.add (window.add (window.add piece_348 piece_356)
    (window.add piece_364 piece_372))
    (window.add (window.add piece_380 piece_388)
    (window.add piece_396 piece_404))))
    (window.add (window.add (window.add piece_412 (window.add piece_420 piece_428))
    (window.add (window.add piece_436 piece_444)
    (window.add piece_452 piece_460)))
    (window.add (window.add (window.add piece_468 piece_476)
    (window.add piece_484 piece_492))
    (window.add (window.add piece_500 piece_508)
    (window.add piece_516 piece_524)))))

end A211384Bit19
#print axioms A211384Bit19.strip_292
