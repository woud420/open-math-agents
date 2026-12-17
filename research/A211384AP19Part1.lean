import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 7500 through 14999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_250 : window 250 5 := by decide +kernel
private theorem sub_255 : window 255 5 := by decide +kernel
private theorem sub_260 : window 260 5 := by decide +kernel
private theorem sub_265 : window 265 5 := by decide +kernel
private theorem sub_270 : window 270 5 := by decide +kernel
private theorem sub_275 : window 275 5 := by decide +kernel
private theorem sub_280 : window 280 5 := by decide +kernel
private theorem sub_285 : window 285 5 := by decide +kernel
private theorem sub_290 : window 290 5 := by decide +kernel
private theorem sub_295 : window 295 5 := by decide +kernel
private theorem sub_300 : window 300 5 := by decide +kernel
private theorem sub_305 : window 305 5 := by decide +kernel
private theorem sub_310 : window 310 5 := by decide +kernel
private theorem sub_315 : window 315 5 := by decide +kernel
private theorem sub_320 : window 320 5 := by decide +kernel
private theorem sub_325 : window 325 5 := by decide +kernel
private theorem sub_330 : window 330 5 := by decide +kernel
private theorem sub_335 : window 335 5 := by decide +kernel
private theorem sub_340 : window 340 5 := by decide +kernel
private theorem sub_345 : window 345 5 := by decide +kernel
private theorem sub_350 : window 350 5 := by decide +kernel
private theorem sub_355 : window 355 5 := by decide +kernel
private theorem sub_360 : window 360 5 := by decide +kernel
private theorem sub_365 : window 365 5 := by decide +kernel
private theorem sub_370 : window 370 5 := by decide +kernel
private theorem sub_375 : window 375 5 := by decide +kernel
private theorem sub_380 : window 380 5 := by decide +kernel
private theorem sub_385 : window 385 5 := by decide +kernel
private theorem sub_390 : window 390 5 := by decide +kernel
private theorem sub_395 : window 395 5 := by decide +kernel
private theorem sub_400 : window 400 5 := by decide +kernel
private theorem sub_405 : window 405 5 := by decide +kernel
private theorem sub_410 : window 410 5 := by decide +kernel
private theorem sub_415 : window 415 5 := by decide +kernel
private theorem sub_420 : window 420 5 := by decide +kernel
private theorem sub_425 : window 425 5 := by decide +kernel
private theorem sub_430 : window 430 5 := by decide +kernel
private theorem sub_435 : window 435 5 := by decide +kernel
private theorem sub_440 : window 440 5 := by decide +kernel
private theorem sub_445 : window 445 5 := by decide +kernel
private theorem sub_450 : window 450 5 := by decide +kernel
private theorem sub_455 : window 455 5 := by decide +kernel
private theorem sub_460 : window 460 5 := by decide +kernel
private theorem sub_465 : window 465 5 := by decide +kernel
private theorem sub_470 : window 470 5 := by decide +kernel
private theorem sub_475 : window 475 5 := by decide +kernel
private theorem sub_480 : window 480 5 := by decide +kernel
private theorem sub_485 : window 485 5 := by decide +kernel
private theorem sub_490 : window 490 5 := by decide +kernel
private theorem sub_495 : window 495 5 := by decide +kernel

theorem sweep_1 : window 250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_250 (window.add sub_255 sub_260))
    (window.add sub_265 (window.add sub_270 sub_275)))
    (window.add (window.add sub_280 (window.add sub_285 sub_290))
    (window.add sub_295 (window.add sub_300 sub_305))))
    (window.add (window.add (window.add sub_310 (window.add sub_315 sub_320))
    (window.add sub_325 (window.add sub_330 sub_335)))
    (window.add (window.add sub_340 (window.add sub_345 sub_350))
    (window.add (window.add sub_355 sub_360)
    (window.add sub_365 sub_370)))))
    (window.add (window.add (window.add (window.add sub_375 (window.add sub_380 sub_385))
    (window.add sub_390 (window.add sub_395 sub_400)))
    (window.add (window.add sub_405 (window.add sub_410 sub_415))
    (window.add sub_420 (window.add sub_425 sub_430))))
    (window.add (window.add (window.add sub_435 (window.add sub_440 sub_445))
    (window.add sub_450 (window.add sub_455 sub_460)))
    (window.add (window.add sub_465 (window.add sub_470 sub_475))
    (window.add (window.add sub_480 sub_485)
    (window.add sub_490 sub_495))))))

end A211384AP19
#print axioms A211384AP19.sweep_1
