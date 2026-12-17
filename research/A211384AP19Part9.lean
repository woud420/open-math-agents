import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 67500 through 74999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_2250 : window 2250 5 := by decide +kernel
private theorem sub_2255 : window 2255 5 := by decide +kernel
private theorem sub_2260 : window 2260 5 := by decide +kernel
private theorem sub_2265 : window 2265 5 := by decide +kernel
private theorem sub_2270 : window 2270 5 := by decide +kernel
private theorem sub_2275 : window 2275 5 := by decide +kernel
private theorem sub_2280 : window 2280 5 := by decide +kernel
private theorem sub_2285 : window 2285 5 := by decide +kernel
private theorem sub_2290 : window 2290 5 := by decide +kernel
private theorem sub_2295 : window 2295 5 := by decide +kernel
private theorem sub_2300 : window 2300 5 := by decide +kernel
private theorem sub_2305 : window 2305 5 := by decide +kernel
private theorem sub_2310 : window 2310 5 := by decide +kernel
private theorem sub_2315 : window 2315 5 := by decide +kernel
private theorem sub_2320 : window 2320 5 := by decide +kernel
private theorem sub_2325 : window 2325 5 := by decide +kernel
private theorem sub_2330 : window 2330 5 := by decide +kernel
private theorem sub_2335 : window 2335 5 := by decide +kernel
private theorem sub_2340 : window 2340 5 := by decide +kernel
private theorem sub_2345 : window 2345 5 := by decide +kernel
private theorem sub_2350 : window 2350 5 := by decide +kernel
private theorem sub_2355 : window 2355 5 := by decide +kernel
private theorem sub_2360 : window 2360 5 := by decide +kernel
private theorem sub_2365 : window 2365 5 := by decide +kernel
private theorem sub_2370 : window 2370 5 := by decide +kernel
private theorem sub_2375 : window 2375 5 := by decide +kernel
private theorem sub_2380 : window 2380 5 := by decide +kernel
private theorem sub_2385 : window 2385 5 := by decide +kernel
private theorem sub_2390 : window 2390 5 := by decide +kernel
private theorem sub_2395 : window 2395 5 := by decide +kernel
private theorem sub_2400 : window 2400 5 := by decide +kernel
private theorem sub_2405 : window 2405 5 := by decide +kernel
private theorem sub_2410 : window 2410 5 := by decide +kernel
private theorem sub_2415 : window 2415 5 := by decide +kernel
private theorem sub_2420 : window 2420 5 := by decide +kernel
private theorem sub_2425 : window 2425 5 := by decide +kernel
private theorem sub_2430 : window 2430 5 := by decide +kernel
private theorem sub_2435 : window 2435 5 := by decide +kernel
private theorem sub_2440 : window 2440 5 := by decide +kernel
private theorem sub_2445 : window 2445 5 := by decide +kernel
private theorem sub_2450 : window 2450 5 := by decide +kernel
private theorem sub_2455 : window 2455 5 := by decide +kernel
private theorem sub_2460 : window 2460 5 := by decide +kernel
private theorem sub_2465 : window 2465 5 := by decide +kernel
private theorem sub_2470 : window 2470 5 := by decide +kernel
private theorem sub_2475 : window 2475 5 := by decide +kernel
private theorem sub_2480 : window 2480 5 := by decide +kernel
private theorem sub_2485 : window 2485 5 := by decide +kernel
private theorem sub_2490 : window 2490 5 := by decide +kernel
private theorem sub_2495 : window 2495 5 := by decide +kernel

theorem sweep_9 : window 2250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_2250 (window.add sub_2255 sub_2260))
    (window.add sub_2265 (window.add sub_2270 sub_2275)))
    (window.add (window.add sub_2280 (window.add sub_2285 sub_2290))
    (window.add sub_2295 (window.add sub_2300 sub_2305))))
    (window.add (window.add (window.add sub_2310 (window.add sub_2315 sub_2320))
    (window.add sub_2325 (window.add sub_2330 sub_2335)))
    (window.add (window.add sub_2340 (window.add sub_2345 sub_2350))
    (window.add (window.add sub_2355 sub_2360)
    (window.add sub_2365 sub_2370)))))
    (window.add (window.add (window.add (window.add sub_2375 (window.add sub_2380 sub_2385))
    (window.add sub_2390 (window.add sub_2395 sub_2400)))
    (window.add (window.add sub_2405 (window.add sub_2410 sub_2415))
    (window.add sub_2420 (window.add sub_2425 sub_2430))))
    (window.add (window.add (window.add sub_2435 (window.add sub_2440 sub_2445))
    (window.add sub_2450 (window.add sub_2455 sub_2460)))
    (window.add (window.add sub_2465 (window.add sub_2470 sub_2475))
    (window.add (window.add sub_2480 sub_2485)
    (window.add sub_2490 sub_2495))))))

end A211384AP19
#print axioms A211384AP19.sweep_9
