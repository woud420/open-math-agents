import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 941568 through 1033727
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_2452 : window 2452 8 1624700000 := by decide +kernel
private theorem piece_2460 : window 2460 8 1624700000 := by decide +kernel
private theorem piece_2468 : window 2468 8 1624700000 := by decide +kernel
private theorem piece_2476 : window 2476 8 1624700000 := by decide +kernel
private theorem piece_2484 : window 2484 8 1624700000 := by decide +kernel
private theorem piece_2492 : window 2492 8 1624700000 := by decide +kernel
private theorem piece_2500 : window 2500 8 1624700000 := by decide +kernel
private theorem piece_2508 : window 2508 8 1624700000 := by decide +kernel
private theorem piece_2516 : window 2516 8 1624700000 := by decide +kernel
private theorem piece_2524 : window 2524 8 1624700000 := by decide +kernel
private theorem piece_2532 : window 2532 8 1624700000 := by decide +kernel
private theorem piece_2540 : window 2540 8 1624700000 := by decide +kernel
private theorem piece_2548 : window 2548 8 1624700000 := by decide +kernel
private theorem piece_2556 : window 2556 8 1624700000 := by decide +kernel
private theorem piece_2564 : window 2564 8 1624700000 := by decide +kernel
private theorem piece_2572 : window 2572 8 1624700000 := by decide +kernel
private theorem piece_2580 : window 2580 8 1624700000 := by decide +kernel
private theorem piece_2588 : window 2588 8 1624700000 := by decide +kernel
private theorem piece_2596 : window 2596 8 1624700000 := by decide +kernel
private theorem piece_2604 : window 2604 8 1624700000 := by decide +kernel
private theorem piece_2612 : window 2612 8 1624700000 := by decide +kernel
private theorem piece_2620 : window 2620 8 1624700000 := by decide +kernel
private theorem piece_2628 : window 2628 8 1624700000 := by decide +kernel
private theorem piece_2636 : window 2636 8 1624700000 := by decide +kernel
private theorem piece_2644 : window 2644 8 1624700000 := by decide +kernel
private theorem piece_2652 : window 2652 8 1624700000 := by decide +kernel
private theorem piece_2660 : window 2660 8 1624700000 := by decide +kernel
private theorem piece_2668 : window 2668 8 1624700000 := by decide +kernel
private theorem piece_2676 : window 2676 8 1624700000 := by decide +kernel
private theorem piece_2684 : window 2684 8 1624700000 := by decide +kernel

theorem strip_2452 : window 2452 240 1624700000 :=
  (window.add (window.add (window.add (window.add piece_2452 (window.add piece_2460 piece_2468))
    (window.add (window.add piece_2476 piece_2484)
    (window.add piece_2492 piece_2500)))
    (window.add (window.add (window.add piece_2508 piece_2516)
    (window.add piece_2524 piece_2532))
    (window.add (window.add piece_2540 piece_2548)
    (window.add piece_2556 piece_2564))))
    (window.add (window.add (window.add piece_2572 (window.add piece_2580 piece_2588))
    (window.add (window.add piece_2596 piece_2604)
    (window.add piece_2612 piece_2620)))
    (window.add (window.add (window.add piece_2628 piece_2636)
    (window.add piece_2644 piece_2652))
    (window.add (window.add piece_2660 piece_2668)
    (window.add piece_2676 piece_2684)))))

end A211384Bit19
#print axioms A211384Bit19.strip_2452
