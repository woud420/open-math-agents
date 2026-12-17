import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 277500 through 284999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_9250 : window 9250 5 := by decide +kernel
private theorem sub_9255 : window 9255 5 := by decide +kernel
private theorem sub_9260 : window 9260 5 := by decide +kernel
private theorem sub_9265 : window 9265 5 := by decide +kernel
private theorem sub_9270 : window 9270 5 := by decide +kernel
private theorem sub_9275 : window 9275 5 := by decide +kernel
private theorem sub_9280 : window 9280 5 := by decide +kernel
private theorem sub_9285 : window 9285 5 := by decide +kernel
private theorem sub_9290 : window 9290 5 := by decide +kernel
private theorem sub_9295 : window 9295 5 := by decide +kernel
private theorem sub_9300 : window 9300 5 := by decide +kernel
private theorem sub_9305 : window 9305 5 := by decide +kernel
private theorem sub_9310 : window 9310 5 := by decide +kernel
private theorem sub_9315 : window 9315 5 := by decide +kernel
private theorem sub_9320 : window 9320 5 := by decide +kernel
private theorem sub_9325 : window 9325 5 := by decide +kernel
private theorem sub_9330 : window 9330 5 := by decide +kernel
private theorem sub_9335 : window 9335 5 := by decide +kernel
private theorem sub_9340 : window 9340 5 := by decide +kernel
private theorem sub_9345 : window 9345 5 := by decide +kernel
private theorem sub_9350 : window 9350 5 := by decide +kernel
private theorem sub_9355 : window 9355 5 := by decide +kernel
private theorem sub_9360 : window 9360 5 := by decide +kernel
private theorem sub_9365 : window 9365 5 := by decide +kernel
private theorem sub_9370 : window 9370 5 := by decide +kernel
private theorem sub_9375 : window 9375 5 := by decide +kernel
private theorem sub_9380 : window 9380 5 := by decide +kernel
private theorem sub_9385 : window 9385 5 := by decide +kernel
private theorem sub_9390 : window 9390 5 := by decide +kernel
private theorem sub_9395 : window 9395 5 := by decide +kernel
private theorem sub_9400 : window 9400 5 := by decide +kernel
private theorem sub_9405 : window 9405 5 := by decide +kernel
private theorem sub_9410 : window 9410 5 := by decide +kernel
private theorem sub_9415 : window 9415 5 := by decide +kernel
private theorem sub_9420 : window 9420 5 := by decide +kernel
private theorem sub_9425 : window 9425 5 := by decide +kernel
private theorem sub_9430 : window 9430 5 := by decide +kernel
private theorem sub_9435 : window 9435 5 := by decide +kernel
private theorem sub_9440 : window 9440 5 := by decide +kernel
private theorem sub_9445 : window 9445 5 := by decide +kernel
private theorem sub_9450 : window 9450 5 := by decide +kernel
private theorem sub_9455 : window 9455 5 := by decide +kernel
private theorem sub_9460 : window 9460 5 := by decide +kernel
private theorem sub_9465 : window 9465 5 := by decide +kernel
private theorem sub_9470 : window 9470 5 := by decide +kernel
private theorem sub_9475 : window 9475 5 := by decide +kernel
private theorem sub_9480 : window 9480 5 := by decide +kernel
private theorem sub_9485 : window 9485 5 := by decide +kernel
private theorem sub_9490 : window 9490 5 := by decide +kernel
private theorem sub_9495 : window 9495 5 := by decide +kernel

theorem sweep_37 : window 9250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_9250 (window.add sub_9255 sub_9260))
    (window.add sub_9265 (window.add sub_9270 sub_9275)))
    (window.add (window.add sub_9280 (window.add sub_9285 sub_9290))
    (window.add sub_9295 (window.add sub_9300 sub_9305))))
    (window.add (window.add (window.add sub_9310 (window.add sub_9315 sub_9320))
    (window.add sub_9325 (window.add sub_9330 sub_9335)))
    (window.add (window.add sub_9340 (window.add sub_9345 sub_9350))
    (window.add (window.add sub_9355 sub_9360)
    (window.add sub_9365 sub_9370)))))
    (window.add (window.add (window.add (window.add sub_9375 (window.add sub_9380 sub_9385))
    (window.add sub_9390 (window.add sub_9395 sub_9400)))
    (window.add (window.add sub_9405 (window.add sub_9410 sub_9415))
    (window.add sub_9420 (window.add sub_9425 sub_9430))))
    (window.add (window.add (window.add sub_9435 (window.add sub_9440 sub_9445))
    (window.add sub_9450 (window.add sub_9455 sub_9460)))
    (window.add (window.add sub_9465 (window.add sub_9470 sub_9475))
    (window.add (window.add sub_9480 sub_9485)
    (window.add sub_9490 sub_9495))))))

end A211384AP19
#print axioms A211384AP19.sweep_37
