import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 127500 through 134999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_4250 : window 4250 5 := by decide +kernel
private theorem sub_4255 : window 4255 5 := by decide +kernel
private theorem sub_4260 : window 4260 5 := by decide +kernel
private theorem sub_4265 : window 4265 5 := by decide +kernel
private theorem sub_4270 : window 4270 5 := by decide +kernel
private theorem sub_4275 : window 4275 5 := by decide +kernel
private theorem sub_4280 : window 4280 5 := by decide +kernel
private theorem sub_4285 : window 4285 5 := by decide +kernel
private theorem sub_4290 : window 4290 5 := by decide +kernel
private theorem sub_4295 : window 4295 5 := by decide +kernel
private theorem sub_4300 : window 4300 5 := by decide +kernel
private theorem sub_4305 : window 4305 5 := by decide +kernel
private theorem sub_4310 : window 4310 5 := by decide +kernel
private theorem sub_4315 : window 4315 5 := by decide +kernel
private theorem sub_4320 : window 4320 5 := by decide +kernel
private theorem sub_4325 : window 4325 5 := by decide +kernel
private theorem sub_4330 : window 4330 5 := by decide +kernel
private theorem sub_4335 : window 4335 5 := by decide +kernel
private theorem sub_4340 : window 4340 5 := by decide +kernel
private theorem sub_4345 : window 4345 5 := by decide +kernel
private theorem sub_4350 : window 4350 5 := by decide +kernel
private theorem sub_4355 : window 4355 5 := by decide +kernel
private theorem sub_4360 : window 4360 5 := by decide +kernel
private theorem sub_4365 : window 4365 5 := by decide +kernel
private theorem sub_4370 : window 4370 5 := by decide +kernel
private theorem sub_4375 : window 4375 5 := by decide +kernel
private theorem sub_4380 : window 4380 5 := by decide +kernel
private theorem sub_4385 : window 4385 5 := by decide +kernel
private theorem sub_4390 : window 4390 5 := by decide +kernel
private theorem sub_4395 : window 4395 5 := by decide +kernel
private theorem sub_4400 : window 4400 5 := by decide +kernel
private theorem sub_4405 : window 4405 5 := by decide +kernel
private theorem sub_4410 : window 4410 5 := by decide +kernel
private theorem sub_4415 : window 4415 5 := by decide +kernel
private theorem sub_4420 : window 4420 5 := by decide +kernel
private theorem sub_4425 : window 4425 5 := by decide +kernel
private theorem sub_4430 : window 4430 5 := by decide +kernel
private theorem sub_4435 : window 4435 5 := by decide +kernel
private theorem sub_4440 : window 4440 5 := by decide +kernel
private theorem sub_4445 : window 4445 5 := by decide +kernel
private theorem sub_4450 : window 4450 5 := by decide +kernel
private theorem sub_4455 : window 4455 5 := by decide +kernel
private theorem sub_4460 : window 4460 5 := by decide +kernel
private theorem sub_4465 : window 4465 5 := by decide +kernel
private theorem sub_4470 : window 4470 5 := by decide +kernel
private theorem sub_4475 : window 4475 5 := by decide +kernel
private theorem sub_4480 : window 4480 5 := by decide +kernel
private theorem sub_4485 : window 4485 5 := by decide +kernel
private theorem sub_4490 : window 4490 5 := by decide +kernel
private theorem sub_4495 : window 4495 5 := by decide +kernel

theorem sweep_17 : window 4250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_4250 (window.add sub_4255 sub_4260))
    (window.add sub_4265 (window.add sub_4270 sub_4275)))
    (window.add (window.add sub_4280 (window.add sub_4285 sub_4290))
    (window.add sub_4295 (window.add sub_4300 sub_4305))))
    (window.add (window.add (window.add sub_4310 (window.add sub_4315 sub_4320))
    (window.add sub_4325 (window.add sub_4330 sub_4335)))
    (window.add (window.add sub_4340 (window.add sub_4345 sub_4350))
    (window.add (window.add sub_4355 sub_4360)
    (window.add sub_4365 sub_4370)))))
    (window.add (window.add (window.add (window.add sub_4375 (window.add sub_4380 sub_4385))
    (window.add sub_4390 (window.add sub_4395 sub_4400)))
    (window.add (window.add sub_4405 (window.add sub_4410 sub_4415))
    (window.add sub_4420 (window.add sub_4425 sub_4430))))
    (window.add (window.add (window.add sub_4435 (window.add sub_4440 sub_4445))
    (window.add sub_4450 (window.add sub_4455 sub_4460)))
    (window.add (window.add sub_4465 (window.add sub_4470 sub_4475))
    (window.add (window.add sub_4480 sub_4485)
    (window.add sub_4490 sub_4495))))))

end A211384AP19
#print axioms A211384AP19.sweep_17
