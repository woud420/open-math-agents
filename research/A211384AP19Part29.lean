import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 217500 through 224999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_7250 : window 7250 5 := by decide +kernel
private theorem sub_7255 : window 7255 5 := by decide +kernel
private theorem sub_7260 : window 7260 5 := by decide +kernel
private theorem sub_7265 : window 7265 5 := by decide +kernel
private theorem sub_7270 : window 7270 5 := by decide +kernel
private theorem sub_7275 : window 7275 5 := by decide +kernel
private theorem sub_7280 : window 7280 5 := by decide +kernel
private theorem sub_7285 : window 7285 5 := by decide +kernel
private theorem sub_7290 : window 7290 5 := by decide +kernel
private theorem sub_7295 : window 7295 5 := by decide +kernel
private theorem sub_7300 : window 7300 5 := by decide +kernel
private theorem sub_7305 : window 7305 5 := by decide +kernel
private theorem sub_7310 : window 7310 5 := by decide +kernel
private theorem sub_7315 : window 7315 5 := by decide +kernel
private theorem sub_7320 : window 7320 5 := by decide +kernel
private theorem sub_7325 : window 7325 5 := by decide +kernel
private theorem sub_7330 : window 7330 5 := by decide +kernel
private theorem sub_7335 : window 7335 5 := by decide +kernel
private theorem sub_7340 : window 7340 5 := by decide +kernel
private theorem sub_7345 : window 7345 5 := by decide +kernel
private theorem sub_7350 : window 7350 5 := by decide +kernel
private theorem sub_7355 : window 7355 5 := by decide +kernel
private theorem sub_7360 : window 7360 5 := by decide +kernel
private theorem sub_7365 : window 7365 5 := by decide +kernel
private theorem sub_7370 : window 7370 5 := by decide +kernel
private theorem sub_7375 : window 7375 5 := by decide +kernel
private theorem sub_7380 : window 7380 5 := by decide +kernel
private theorem sub_7385 : window 7385 5 := by decide +kernel
private theorem sub_7390 : window 7390 5 := by decide +kernel
private theorem sub_7395 : window 7395 5 := by decide +kernel
private theorem sub_7400 : window 7400 5 := by decide +kernel
private theorem sub_7405 : window 7405 5 := by decide +kernel
private theorem sub_7410 : window 7410 5 := by decide +kernel
private theorem sub_7415 : window 7415 5 := by decide +kernel
private theorem sub_7420 : window 7420 5 := by decide +kernel
private theorem sub_7425 : window 7425 5 := by decide +kernel
private theorem sub_7430 : window 7430 5 := by decide +kernel
private theorem sub_7435 : window 7435 5 := by decide +kernel
private theorem sub_7440 : window 7440 5 := by decide +kernel
private theorem sub_7445 : window 7445 5 := by decide +kernel
private theorem sub_7450 : window 7450 5 := by decide +kernel
private theorem sub_7455 : window 7455 5 := by decide +kernel
private theorem sub_7460 : window 7460 5 := by decide +kernel
private theorem sub_7465 : window 7465 5 := by decide +kernel
private theorem sub_7470 : window 7470 5 := by decide +kernel
private theorem sub_7475 : window 7475 5 := by decide +kernel
private theorem sub_7480 : window 7480 5 := by decide +kernel
private theorem sub_7485 : window 7485 5 := by decide +kernel
private theorem sub_7490 : window 7490 5 := by decide +kernel
private theorem sub_7495 : window 7495 5 := by decide +kernel

theorem sweep_29 : window 7250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_7250 (window.add sub_7255 sub_7260))
    (window.add sub_7265 (window.add sub_7270 sub_7275)))
    (window.add (window.add sub_7280 (window.add sub_7285 sub_7290))
    (window.add sub_7295 (window.add sub_7300 sub_7305))))
    (window.add (window.add (window.add sub_7310 (window.add sub_7315 sub_7320))
    (window.add sub_7325 (window.add sub_7330 sub_7335)))
    (window.add (window.add sub_7340 (window.add sub_7345 sub_7350))
    (window.add (window.add sub_7355 sub_7360)
    (window.add sub_7365 sub_7370)))))
    (window.add (window.add (window.add (window.add sub_7375 (window.add sub_7380 sub_7385))
    (window.add sub_7390 (window.add sub_7395 sub_7400)))
    (window.add (window.add sub_7405 (window.add sub_7410 sub_7415))
    (window.add sub_7420 (window.add sub_7425 sub_7430))))
    (window.add (window.add (window.add sub_7435 (window.add sub_7440 sub_7445))
    (window.add sub_7450 (window.add sub_7455 sub_7460)))
    (window.add (window.add sub_7465 (window.add sub_7470 sub_7475))
    (window.add (window.add sub_7480 sub_7485)
    (window.add sub_7490 sub_7495))))))

end A211384AP19
#print axioms A211384AP19.sweep_29
