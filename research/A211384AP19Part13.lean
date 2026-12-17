import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 97500 through 104999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_3250 : window 3250 5 := by decide +kernel
private theorem sub_3255 : window 3255 5 := by decide +kernel
private theorem sub_3260 : window 3260 5 := by decide +kernel
private theorem sub_3265 : window 3265 5 := by decide +kernel
private theorem sub_3270 : window 3270 5 := by decide +kernel
private theorem sub_3275 : window 3275 5 := by decide +kernel
private theorem sub_3280 : window 3280 5 := by decide +kernel
private theorem sub_3285 : window 3285 5 := by decide +kernel
private theorem sub_3290 : window 3290 5 := by decide +kernel
private theorem sub_3295 : window 3295 5 := by decide +kernel
private theorem sub_3300 : window 3300 5 := by decide +kernel
private theorem sub_3305 : window 3305 5 := by decide +kernel
private theorem sub_3310 : window 3310 5 := by decide +kernel
private theorem sub_3315 : window 3315 5 := by decide +kernel
private theorem sub_3320 : window 3320 5 := by decide +kernel
private theorem sub_3325 : window 3325 5 := by decide +kernel
private theorem sub_3330 : window 3330 5 := by decide +kernel
private theorem sub_3335 : window 3335 5 := by decide +kernel
private theorem sub_3340 : window 3340 5 := by decide +kernel
private theorem sub_3345 : window 3345 5 := by decide +kernel
private theorem sub_3350 : window 3350 5 := by decide +kernel
private theorem sub_3355 : window 3355 5 := by decide +kernel
private theorem sub_3360 : window 3360 5 := by decide +kernel
private theorem sub_3365 : window 3365 5 := by decide +kernel
private theorem sub_3370 : window 3370 5 := by decide +kernel
private theorem sub_3375 : window 3375 5 := by decide +kernel
private theorem sub_3380 : window 3380 5 := by decide +kernel
private theorem sub_3385 : window 3385 5 := by decide +kernel
private theorem sub_3390 : window 3390 5 := by decide +kernel
private theorem sub_3395 : window 3395 5 := by decide +kernel
private theorem sub_3400 : window 3400 5 := by decide +kernel
private theorem sub_3405 : window 3405 5 := by decide +kernel
private theorem sub_3410 : window 3410 5 := by decide +kernel
private theorem sub_3415 : window 3415 5 := by decide +kernel
private theorem sub_3420 : window 3420 5 := by decide +kernel
private theorem sub_3425 : window 3425 5 := by decide +kernel
private theorem sub_3430 : window 3430 5 := by decide +kernel
private theorem sub_3435 : window 3435 5 := by decide +kernel
private theorem sub_3440 : window 3440 5 := by decide +kernel
private theorem sub_3445 : window 3445 5 := by decide +kernel
private theorem sub_3450 : window 3450 5 := by decide +kernel
private theorem sub_3455 : window 3455 5 := by decide +kernel
private theorem sub_3460 : window 3460 5 := by decide +kernel
private theorem sub_3465 : window 3465 5 := by decide +kernel
private theorem sub_3470 : window 3470 5 := by decide +kernel
private theorem sub_3475 : window 3475 5 := by decide +kernel
private theorem sub_3480 : window 3480 5 := by decide +kernel
private theorem sub_3485 : window 3485 5 := by decide +kernel
private theorem sub_3490 : window 3490 5 := by decide +kernel
private theorem sub_3495 : window 3495 5 := by decide +kernel

theorem sweep_13 : window 3250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_3250 (window.add sub_3255 sub_3260))
    (window.add sub_3265 (window.add sub_3270 sub_3275)))
    (window.add (window.add sub_3280 (window.add sub_3285 sub_3290))
    (window.add sub_3295 (window.add sub_3300 sub_3305))))
    (window.add (window.add (window.add sub_3310 (window.add sub_3315 sub_3320))
    (window.add sub_3325 (window.add sub_3330 sub_3335)))
    (window.add (window.add sub_3340 (window.add sub_3345 sub_3350))
    (window.add (window.add sub_3355 sub_3360)
    (window.add sub_3365 sub_3370)))))
    (window.add (window.add (window.add (window.add sub_3375 (window.add sub_3380 sub_3385))
    (window.add sub_3390 (window.add sub_3395 sub_3400)))
    (window.add (window.add sub_3405 (window.add sub_3410 sub_3415))
    (window.add sub_3420 (window.add sub_3425 sub_3430))))
    (window.add (window.add (window.add sub_3435 (window.add sub_3440 sub_3445))
    (window.add sub_3450 (window.add sub_3455 sub_3460)))
    (window.add (window.add sub_3465 (window.add sub_3470 sub_3475))
    (window.add (window.add sub_3480 sub_3485)
    (window.add sub_3490 sub_3495))))))

end A211384AP19
#print axioms A211384AP19.sweep_13
