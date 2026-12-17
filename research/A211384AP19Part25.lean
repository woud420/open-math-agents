import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 187500 through 194999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_6250 : window 6250 5 := by decide +kernel
private theorem sub_6255 : window 6255 5 := by decide +kernel
private theorem sub_6260 : window 6260 5 := by decide +kernel
private theorem sub_6265 : window 6265 5 := by decide +kernel
private theorem sub_6270 : window 6270 5 := by decide +kernel
private theorem sub_6275 : window 6275 5 := by decide +kernel
private theorem sub_6280 : window 6280 5 := by decide +kernel
private theorem sub_6285 : window 6285 5 := by decide +kernel
private theorem sub_6290 : window 6290 5 := by decide +kernel
private theorem sub_6295 : window 6295 5 := by decide +kernel
private theorem sub_6300 : window 6300 5 := by decide +kernel
private theorem sub_6305 : window 6305 5 := by decide +kernel
private theorem sub_6310 : window 6310 5 := by decide +kernel
private theorem sub_6315 : window 6315 5 := by decide +kernel
private theorem sub_6320 : window 6320 5 := by decide +kernel
private theorem sub_6325 : window 6325 5 := by decide +kernel
private theorem sub_6330 : window 6330 5 := by decide +kernel
private theorem sub_6335 : window 6335 5 := by decide +kernel
private theorem sub_6340 : window 6340 5 := by decide +kernel
private theorem sub_6345 : window 6345 5 := by decide +kernel
private theorem sub_6350 : window 6350 5 := by decide +kernel
private theorem sub_6355 : window 6355 5 := by decide +kernel
private theorem sub_6360 : window 6360 5 := by decide +kernel
private theorem sub_6365 : window 6365 5 := by decide +kernel
private theorem sub_6370 : window 6370 5 := by decide +kernel
private theorem sub_6375 : window 6375 5 := by decide +kernel
private theorem sub_6380 : window 6380 5 := by decide +kernel
private theorem sub_6385 : window 6385 5 := by decide +kernel
private theorem sub_6390 : window 6390 5 := by decide +kernel
private theorem sub_6395 : window 6395 5 := by decide +kernel
private theorem sub_6400 : window 6400 5 := by decide +kernel
private theorem sub_6405 : window 6405 5 := by decide +kernel
private theorem sub_6410 : window 6410 5 := by decide +kernel
private theorem sub_6415 : window 6415 5 := by decide +kernel
private theorem sub_6420 : window 6420 5 := by decide +kernel
private theorem sub_6425 : window 6425 5 := by decide +kernel
private theorem sub_6430 : window 6430 5 := by decide +kernel
private theorem sub_6435 : window 6435 5 := by decide +kernel
private theorem sub_6440 : window 6440 5 := by decide +kernel
private theorem sub_6445 : window 6445 5 := by decide +kernel
private theorem sub_6450 : window 6450 5 := by decide +kernel
private theorem sub_6455 : window 6455 5 := by decide +kernel
private theorem sub_6460 : window 6460 5 := by decide +kernel
private theorem sub_6465 : window 6465 5 := by decide +kernel
private theorem sub_6470 : window 6470 5 := by decide +kernel
private theorem sub_6475 : window 6475 5 := by decide +kernel
private theorem sub_6480 : window 6480 5 := by decide +kernel
private theorem sub_6485 : window 6485 5 := by decide +kernel
private theorem sub_6490 : window 6490 5 := by decide +kernel
private theorem sub_6495 : window 6495 5 := by decide +kernel

theorem sweep_25 : window 6250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_6250 (window.add sub_6255 sub_6260))
    (window.add sub_6265 (window.add sub_6270 sub_6275)))
    (window.add (window.add sub_6280 (window.add sub_6285 sub_6290))
    (window.add sub_6295 (window.add sub_6300 sub_6305))))
    (window.add (window.add (window.add sub_6310 (window.add sub_6315 sub_6320))
    (window.add sub_6325 (window.add sub_6330 sub_6335)))
    (window.add (window.add sub_6340 (window.add sub_6345 sub_6350))
    (window.add (window.add sub_6355 sub_6360)
    (window.add sub_6365 sub_6370)))))
    (window.add (window.add (window.add (window.add sub_6375 (window.add sub_6380 sub_6385))
    (window.add sub_6390 (window.add sub_6395 sub_6400)))
    (window.add (window.add sub_6405 (window.add sub_6410 sub_6415))
    (window.add sub_6420 (window.add sub_6425 sub_6430))))
    (window.add (window.add (window.add sub_6435 (window.add sub_6440 sub_6445))
    (window.add sub_6450 (window.add sub_6455 sub_6460)))
    (window.add (window.add sub_6465 (window.add sub_6470 sub_6475))
    (window.add (window.add sub_6480 sub_6485)
    (window.add sub_6490 sub_6495))))))

end A211384AP19
#print axioms A211384AP19.sweep_25
