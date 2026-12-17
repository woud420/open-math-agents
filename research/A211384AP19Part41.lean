import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 307500 through 314999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_10250 : window 10250 5 := by decide +kernel
private theorem sub_10255 : window 10255 5 := by decide +kernel
private theorem sub_10260 : window 10260 5 := by decide +kernel
private theorem sub_10265 : window 10265 5 := by decide +kernel
private theorem sub_10270 : window 10270 5 := by decide +kernel
private theorem sub_10275 : window 10275 5 := by decide +kernel
private theorem sub_10280 : window 10280 5 := by decide +kernel
private theorem sub_10285 : window 10285 5 := by decide +kernel
private theorem sub_10290 : window 10290 5 := by decide +kernel
private theorem sub_10295 : window 10295 5 := by decide +kernel
private theorem sub_10300 : window 10300 5 := by decide +kernel
private theorem sub_10305 : window 10305 5 := by decide +kernel
private theorem sub_10310 : window 10310 5 := by decide +kernel
private theorem sub_10315 : window 10315 5 := by decide +kernel
private theorem sub_10320 : window 10320 5 := by decide +kernel
private theorem sub_10325 : window 10325 5 := by decide +kernel
private theorem sub_10330 : window 10330 5 := by decide +kernel
private theorem sub_10335 : window 10335 5 := by decide +kernel
private theorem sub_10340 : window 10340 5 := by decide +kernel
private theorem sub_10345 : window 10345 5 := by decide +kernel
private theorem sub_10350 : window 10350 5 := by decide +kernel
private theorem sub_10355 : window 10355 5 := by decide +kernel
private theorem sub_10360 : window 10360 5 := by decide +kernel
private theorem sub_10365 : window 10365 5 := by decide +kernel
private theorem sub_10370 : window 10370 5 := by decide +kernel
private theorem sub_10375 : window 10375 5 := by decide +kernel
private theorem sub_10380 : window 10380 5 := by decide +kernel
private theorem sub_10385 : window 10385 5 := by decide +kernel
private theorem sub_10390 : window 10390 5 := by decide +kernel
private theorem sub_10395 : window 10395 5 := by decide +kernel
private theorem sub_10400 : window 10400 5 := by decide +kernel
private theorem sub_10405 : window 10405 5 := by decide +kernel
private theorem sub_10410 : window 10410 5 := by decide +kernel
private theorem sub_10415 : window 10415 5 := by decide +kernel
private theorem sub_10420 : window 10420 5 := by decide +kernel
private theorem sub_10425 : window 10425 5 := by decide +kernel
private theorem sub_10430 : window 10430 5 := by decide +kernel
private theorem sub_10435 : window 10435 5 := by decide +kernel
private theorem sub_10440 : window 10440 5 := by decide +kernel
private theorem sub_10445 : window 10445 5 := by decide +kernel
private theorem sub_10450 : window 10450 5 := by decide +kernel
private theorem sub_10455 : window 10455 5 := by decide +kernel
private theorem sub_10460 : window 10460 5 := by decide +kernel
private theorem sub_10465 : window 10465 5 := by decide +kernel
private theorem sub_10470 : window 10470 5 := by decide +kernel
private theorem sub_10475 : window 10475 5 := by decide +kernel
private theorem sub_10480 : window 10480 5 := by decide +kernel
private theorem sub_10485 : window 10485 5 := by decide +kernel
private theorem sub_10490 : window 10490 5 := by decide +kernel
private theorem sub_10495 : window 10495 5 := by decide +kernel

theorem sweep_41 : window 10250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_10250 (window.add sub_10255 sub_10260))
    (window.add sub_10265 (window.add sub_10270 sub_10275)))
    (window.add (window.add sub_10280 (window.add sub_10285 sub_10290))
    (window.add sub_10295 (window.add sub_10300 sub_10305))))
    (window.add (window.add (window.add sub_10310 (window.add sub_10315 sub_10320))
    (window.add sub_10325 (window.add sub_10330 sub_10335)))
    (window.add (window.add sub_10340 (window.add sub_10345 sub_10350))
    (window.add (window.add sub_10355 sub_10360)
    (window.add sub_10365 sub_10370)))))
    (window.add (window.add (window.add (window.add sub_10375 (window.add sub_10380 sub_10385))
    (window.add sub_10390 (window.add sub_10395 sub_10400)))
    (window.add (window.add sub_10405 (window.add sub_10410 sub_10415))
    (window.add sub_10420 (window.add sub_10425 sub_10430))))
    (window.add (window.add (window.add sub_10435 (window.add sub_10440 sub_10445))
    (window.add sub_10450 (window.add sub_10455 sub_10460)))
    (window.add (window.add sub_10465 (window.add sub_10470 sub_10475))
    (window.add (window.add sub_10480 sub_10485)
    (window.add sub_10490 sub_10495))))))

end A211384AP19
#print axioms A211384AP19.sweep_41
