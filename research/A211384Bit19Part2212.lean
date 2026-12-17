import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 849408 through 941567
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_2212 : window 2212 8 1624700000 := by decide +kernel
private theorem piece_2220 : window 2220 8 1624700000 := by decide +kernel
private theorem piece_2228 : window 2228 8 1624700000 := by decide +kernel
private theorem piece_2236 : window 2236 8 1624700000 := by decide +kernel
private theorem piece_2244 : window 2244 8 1624700000 := by decide +kernel
private theorem piece_2252 : window 2252 8 1624700000 := by decide +kernel
private theorem piece_2260 : window 2260 8 1624700000 := by decide +kernel
private theorem piece_2268 : window 2268 8 1624700000 := by decide +kernel
private theorem piece_2276 : window 2276 8 1624700000 := by decide +kernel
private theorem piece_2284 : window 2284 8 1624700000 := by decide +kernel
private theorem piece_2292 : window 2292 8 1624700000 := by decide +kernel
private theorem piece_2300 : window 2300 8 1624700000 := by decide +kernel
private theorem piece_2308 : window 2308 8 1624700000 := by decide +kernel
private theorem piece_2316 : window 2316 8 1624700000 := by decide +kernel
private theorem piece_2324 : window 2324 8 1624700000 := by decide +kernel
private theorem piece_2332 : window 2332 8 1624700000 := by decide +kernel
private theorem piece_2340 : window 2340 8 1624700000 := by decide +kernel
private theorem piece_2348 : window 2348 8 1624700000 := by decide +kernel
private theorem piece_2356 : window 2356 8 1624700000 := by decide +kernel
private theorem piece_2364 : window 2364 8 1624700000 := by decide +kernel
private theorem piece_2372 : window 2372 8 1624700000 := by decide +kernel
private theorem piece_2380 : window 2380 8 1624700000 := by decide +kernel
private theorem piece_2388 : window 2388 8 1624700000 := by decide +kernel
private theorem piece_2396 : window 2396 8 1624700000 := by decide +kernel
private theorem piece_2404 : window 2404 8 1624700000 := by decide +kernel
private theorem piece_2412 : window 2412 8 1624700000 := by decide +kernel
private theorem piece_2420 : window 2420 8 1624700000 := by decide +kernel
private theorem piece_2428 : window 2428 8 1624700000 := by decide +kernel
private theorem piece_2436 : window 2436 8 1624700000 := by decide +kernel
private theorem piece_2444 : window 2444 8 1624700000 := by decide +kernel

theorem strip_2212 : window 2212 240 1624700000 :=
  (window.add (window.add (window.add (window.add piece_2212 (window.add piece_2220 piece_2228))
    (window.add (window.add piece_2236 piece_2244)
    (window.add piece_2252 piece_2260)))
    (window.add (window.add (window.add piece_2268 piece_2276)
    (window.add piece_2284 piece_2292))
    (window.add (window.add piece_2300 piece_2308)
    (window.add piece_2316 piece_2324))))
    (window.add (window.add (window.add piece_2332 (window.add piece_2340 piece_2348))
    (window.add (window.add piece_2356 piece_2364)
    (window.add piece_2372 piece_2380)))
    (window.add (window.add (window.add piece_2388 piece_2396)
    (window.add piece_2404 piece_2412))
    (window.add (window.add piece_2420 piece_2428)
    (window.add piece_2436 piece_2444)))))

end A211384Bit19
#print axioms A211384Bit19.strip_2212
