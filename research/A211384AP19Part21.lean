import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 157500 through 164999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_5250 : window 5250 5 := by decide +kernel
private theorem sub_5255 : window 5255 5 := by decide +kernel
private theorem sub_5260 : window 5260 5 := by decide +kernel
private theorem sub_5265 : window 5265 5 := by decide +kernel
private theorem sub_5270 : window 5270 5 := by decide +kernel
private theorem sub_5275 : window 5275 5 := by decide +kernel
private theorem sub_5280 : window 5280 5 := by decide +kernel
private theorem sub_5285 : window 5285 5 := by decide +kernel
private theorem sub_5290 : window 5290 5 := by decide +kernel
private theorem sub_5295 : window 5295 5 := by decide +kernel
private theorem sub_5300 : window 5300 5 := by decide +kernel
private theorem sub_5305 : window 5305 5 := by decide +kernel
private theorem sub_5310 : window 5310 5 := by decide +kernel
private theorem sub_5315 : window 5315 5 := by decide +kernel
private theorem sub_5320 : window 5320 5 := by decide +kernel
private theorem sub_5325 : window 5325 5 := by decide +kernel
private theorem sub_5330 : window 5330 5 := by decide +kernel
private theorem sub_5335 : window 5335 5 := by decide +kernel
private theorem sub_5340 : window 5340 5 := by decide +kernel
private theorem sub_5345 : window 5345 5 := by decide +kernel
private theorem sub_5350 : window 5350 5 := by decide +kernel
private theorem sub_5355 : window 5355 5 := by decide +kernel
private theorem sub_5360 : window 5360 5 := by decide +kernel
private theorem sub_5365 : window 5365 5 := by decide +kernel
private theorem sub_5370 : window 5370 5 := by decide +kernel
private theorem sub_5375 : window 5375 5 := by decide +kernel
private theorem sub_5380 : window 5380 5 := by decide +kernel
private theorem sub_5385 : window 5385 5 := by decide +kernel
private theorem sub_5390 : window 5390 5 := by decide +kernel
private theorem sub_5395 : window 5395 5 := by decide +kernel
private theorem sub_5400 : window 5400 5 := by decide +kernel
private theorem sub_5405 : window 5405 5 := by decide +kernel
private theorem sub_5410 : window 5410 5 := by decide +kernel
private theorem sub_5415 : window 5415 5 := by decide +kernel
private theorem sub_5420 : window 5420 5 := by decide +kernel
private theorem sub_5425 : window 5425 5 := by decide +kernel
private theorem sub_5430 : window 5430 5 := by decide +kernel
private theorem sub_5435 : window 5435 5 := by decide +kernel
private theorem sub_5440 : window 5440 5 := by decide +kernel
private theorem sub_5445 : window 5445 5 := by decide +kernel
private theorem sub_5450 : window 5450 5 := by decide +kernel
private theorem sub_5455 : window 5455 5 := by decide +kernel
private theorem sub_5460 : window 5460 5 := by decide +kernel
private theorem sub_5465 : window 5465 5 := by decide +kernel
private theorem sub_5470 : window 5470 5 := by decide +kernel
private theorem sub_5475 : window 5475 5 := by decide +kernel
private theorem sub_5480 : window 5480 5 := by decide +kernel
private theorem sub_5485 : window 5485 5 := by decide +kernel
private theorem sub_5490 : window 5490 5 := by decide +kernel
private theorem sub_5495 : window 5495 5 := by decide +kernel

theorem sweep_21 : window 5250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_5250 (window.add sub_5255 sub_5260))
    (window.add sub_5265 (window.add sub_5270 sub_5275)))
    (window.add (window.add sub_5280 (window.add sub_5285 sub_5290))
    (window.add sub_5295 (window.add sub_5300 sub_5305))))
    (window.add (window.add (window.add sub_5310 (window.add sub_5315 sub_5320))
    (window.add sub_5325 (window.add sub_5330 sub_5335)))
    (window.add (window.add sub_5340 (window.add sub_5345 sub_5350))
    (window.add (window.add sub_5355 sub_5360)
    (window.add sub_5365 sub_5370)))))
    (window.add (window.add (window.add (window.add sub_5375 (window.add sub_5380 sub_5385))
    (window.add sub_5390 (window.add sub_5395 sub_5400)))
    (window.add (window.add sub_5405 (window.add sub_5410 sub_5415))
    (window.add sub_5420 (window.add sub_5425 sub_5430))))
    (window.add (window.add (window.add sub_5435 (window.add sub_5440 sub_5445))
    (window.add sub_5450 (window.add sub_5455 sub_5460)))
    (window.add (window.add sub_5465 (window.add sub_5470 sub_5475))
    (window.add (window.add sub_5480 sub_5485)
    (window.add sub_5490 sub_5495))))))

end A211384AP19
#print axioms A211384AP19.sweep_21
