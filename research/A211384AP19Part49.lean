import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 367500 through 374999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_12250 : window 12250 5 := by decide +kernel
private theorem sub_12255 : window 12255 5 := by decide +kernel
private theorem sub_12260 : window 12260 5 := by decide +kernel
private theorem sub_12265 : window 12265 5 := by decide +kernel
private theorem sub_12270 : window 12270 5 := by decide +kernel
private theorem sub_12275 : window 12275 5 := by decide +kernel
private theorem sub_12280 : window 12280 5 := by decide +kernel
private theorem sub_12285 : window 12285 5 := by decide +kernel
private theorem sub_12290 : window 12290 5 := by decide +kernel
private theorem sub_12295 : window 12295 5 := by decide +kernel
private theorem sub_12300 : window 12300 5 := by decide +kernel
private theorem sub_12305 : window 12305 5 := by decide +kernel
private theorem sub_12310 : window 12310 5 := by decide +kernel
private theorem sub_12315 : window 12315 5 := by decide +kernel
private theorem sub_12320 : window 12320 5 := by decide +kernel
private theorem sub_12325 : window 12325 5 := by decide +kernel
private theorem sub_12330 : window 12330 5 := by decide +kernel
private theorem sub_12335 : window 12335 5 := by decide +kernel
private theorem sub_12340 : window 12340 5 := by decide +kernel
private theorem sub_12345 : window 12345 5 := by decide +kernel
private theorem sub_12350 : window 12350 5 := by decide +kernel
private theorem sub_12355 : window 12355 5 := by decide +kernel
private theorem sub_12360 : window 12360 5 := by decide +kernel
private theorem sub_12365 : window 12365 5 := by decide +kernel
private theorem sub_12370 : window 12370 5 := by decide +kernel
private theorem sub_12375 : window 12375 5 := by decide +kernel
private theorem sub_12380 : window 12380 5 := by decide +kernel
private theorem sub_12385 : window 12385 5 := by decide +kernel
private theorem sub_12390 : window 12390 5 := by decide +kernel
private theorem sub_12395 : window 12395 5 := by decide +kernel
private theorem sub_12400 : window 12400 5 := by decide +kernel
private theorem sub_12405 : window 12405 5 := by decide +kernel
private theorem sub_12410 : window 12410 5 := by decide +kernel
private theorem sub_12415 : window 12415 5 := by decide +kernel
private theorem sub_12420 : window 12420 5 := by decide +kernel
private theorem sub_12425 : window 12425 5 := by decide +kernel
private theorem sub_12430 : window 12430 5 := by decide +kernel
private theorem sub_12435 : window 12435 5 := by decide +kernel
private theorem sub_12440 : window 12440 5 := by decide +kernel
private theorem sub_12445 : window 12445 5 := by decide +kernel
private theorem sub_12450 : window 12450 5 := by decide +kernel
private theorem sub_12455 : window 12455 5 := by decide +kernel
private theorem sub_12460 : window 12460 5 := by decide +kernel
private theorem sub_12465 : window 12465 5 := by decide +kernel
private theorem sub_12470 : window 12470 5 := by decide +kernel
private theorem sub_12475 : window 12475 5 := by decide +kernel
private theorem sub_12480 : window 12480 5 := by decide +kernel
private theorem sub_12485 : window 12485 5 := by decide +kernel
private theorem sub_12490 : window 12490 5 := by decide +kernel
private theorem sub_12495 : window 12495 5 := by decide +kernel

theorem sweep_49 : window 12250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_12250 (window.add sub_12255 sub_12260))
    (window.add sub_12265 (window.add sub_12270 sub_12275)))
    (window.add (window.add sub_12280 (window.add sub_12285 sub_12290))
    (window.add sub_12295 (window.add sub_12300 sub_12305))))
    (window.add (window.add (window.add sub_12310 (window.add sub_12315 sub_12320))
    (window.add sub_12325 (window.add sub_12330 sub_12335)))
    (window.add (window.add sub_12340 (window.add sub_12345 sub_12350))
    (window.add (window.add sub_12355 sub_12360)
    (window.add sub_12365 sub_12370)))))
    (window.add (window.add (window.add (window.add sub_12375 (window.add sub_12380 sub_12385))
    (window.add sub_12390 (window.add sub_12395 sub_12400)))
    (window.add (window.add sub_12405 (window.add sub_12410 sub_12415))
    (window.add sub_12420 (window.add sub_12425 sub_12430))))
    (window.add (window.add (window.add sub_12435 (window.add sub_12440 sub_12445))
    (window.add sub_12450 (window.add sub_12455 sub_12460)))
    (window.add (window.add sub_12465 (window.add sub_12470 sub_12475))
    (window.add (window.add sub_12480 sub_12485)
    (window.add sub_12490 sub_12495))))))

end A211384AP19
#print axioms A211384AP19.sweep_49
