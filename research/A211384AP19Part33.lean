import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 247500 through 254999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_8250 : window 8250 5 := by decide +kernel
private theorem sub_8255 : window 8255 5 := by decide +kernel
private theorem sub_8260 : window 8260 5 := by decide +kernel
private theorem sub_8265 : window 8265 5 := by decide +kernel
private theorem sub_8270 : window 8270 5 := by decide +kernel
private theorem sub_8275 : window 8275 5 := by decide +kernel
private theorem sub_8280 : window 8280 5 := by decide +kernel
private theorem sub_8285 : window 8285 5 := by decide +kernel
private theorem sub_8290 : window 8290 5 := by decide +kernel
private theorem sub_8295 : window 8295 5 := by decide +kernel
private theorem sub_8300 : window 8300 5 := by decide +kernel
private theorem sub_8305 : window 8305 5 := by decide +kernel
private theorem sub_8310 : window 8310 5 := by decide +kernel
private theorem sub_8315 : window 8315 5 := by decide +kernel
private theorem sub_8320 : window 8320 5 := by decide +kernel
private theorem sub_8325 : window 8325 5 := by decide +kernel
private theorem sub_8330 : window 8330 5 := by decide +kernel
private theorem sub_8335 : window 8335 5 := by decide +kernel
private theorem sub_8340 : window 8340 5 := by decide +kernel
private theorem sub_8345 : window 8345 5 := by decide +kernel
private theorem sub_8350 : window 8350 5 := by decide +kernel
private theorem sub_8355 : window 8355 5 := by decide +kernel
private theorem sub_8360 : window 8360 5 := by decide +kernel
private theorem sub_8365 : window 8365 5 := by decide +kernel
private theorem sub_8370 : window 8370 5 := by decide +kernel
private theorem sub_8375 : window 8375 5 := by decide +kernel
private theorem sub_8380 : window 8380 5 := by decide +kernel
private theorem sub_8385 : window 8385 5 := by decide +kernel
private theorem sub_8390 : window 8390 5 := by decide +kernel
private theorem sub_8395 : window 8395 5 := by decide +kernel
private theorem sub_8400 : window 8400 5 := by decide +kernel
private theorem sub_8405 : window 8405 5 := by decide +kernel
private theorem sub_8410 : window 8410 5 := by decide +kernel
private theorem sub_8415 : window 8415 5 := by decide +kernel
private theorem sub_8420 : window 8420 5 := by decide +kernel
private theorem sub_8425 : window 8425 5 := by decide +kernel
private theorem sub_8430 : window 8430 5 := by decide +kernel
private theorem sub_8435 : window 8435 5 := by decide +kernel
private theorem sub_8440 : window 8440 5 := by decide +kernel
private theorem sub_8445 : window 8445 5 := by decide +kernel
private theorem sub_8450 : window 8450 5 := by decide +kernel
private theorem sub_8455 : window 8455 5 := by decide +kernel
private theorem sub_8460 : window 8460 5 := by decide +kernel
private theorem sub_8465 : window 8465 5 := by decide +kernel
private theorem sub_8470 : window 8470 5 := by decide +kernel
private theorem sub_8475 : window 8475 5 := by decide +kernel
private theorem sub_8480 : window 8480 5 := by decide +kernel
private theorem sub_8485 : window 8485 5 := by decide +kernel
private theorem sub_8490 : window 8490 5 := by decide +kernel
private theorem sub_8495 : window 8495 5 := by decide +kernel

theorem sweep_33 : window 8250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_8250 (window.add sub_8255 sub_8260))
    (window.add sub_8265 (window.add sub_8270 sub_8275)))
    (window.add (window.add sub_8280 (window.add sub_8285 sub_8290))
    (window.add sub_8295 (window.add sub_8300 sub_8305))))
    (window.add (window.add (window.add sub_8310 (window.add sub_8315 sub_8320))
    (window.add sub_8325 (window.add sub_8330 sub_8335)))
    (window.add (window.add sub_8340 (window.add sub_8345 sub_8350))
    (window.add (window.add sub_8355 sub_8360)
    (window.add sub_8365 sub_8370)))))
    (window.add (window.add (window.add (window.add sub_8375 (window.add sub_8380 sub_8385))
    (window.add sub_8390 (window.add sub_8395 sub_8400)))
    (window.add (window.add sub_8405 (window.add sub_8410 sub_8415))
    (window.add sub_8420 (window.add sub_8425 sub_8430))))
    (window.add (window.add (window.add sub_8435 (window.add sub_8440 sub_8445))
    (window.add sub_8450 (window.add sub_8455 sub_8460)))
    (window.add (window.add sub_8465 (window.add sub_8470 sub_8475))
    (window.add (window.add sub_8480 sub_8485)
    (window.add sub_8490 sub_8495))))))

end A211384AP19
#print axioms A211384AP19.sweep_33
