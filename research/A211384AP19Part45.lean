import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 337500 through 344999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_11250 : window 11250 5 := by decide +kernel
private theorem sub_11255 : window 11255 5 := by decide +kernel
private theorem sub_11260 : window 11260 5 := by decide +kernel
private theorem sub_11265 : window 11265 5 := by decide +kernel
private theorem sub_11270 : window 11270 5 := by decide +kernel
private theorem sub_11275 : window 11275 5 := by decide +kernel
private theorem sub_11280 : window 11280 5 := by decide +kernel
private theorem sub_11285 : window 11285 5 := by decide +kernel
private theorem sub_11290 : window 11290 5 := by decide +kernel
private theorem sub_11295 : window 11295 5 := by decide +kernel
private theorem sub_11300 : window 11300 5 := by decide +kernel
private theorem sub_11305 : window 11305 5 := by decide +kernel
private theorem sub_11310 : window 11310 5 := by decide +kernel
private theorem sub_11315 : window 11315 5 := by decide +kernel
private theorem sub_11320 : window 11320 5 := by decide +kernel
private theorem sub_11325 : window 11325 5 := by decide +kernel
private theorem sub_11330 : window 11330 5 := by decide +kernel
private theorem sub_11335 : window 11335 5 := by decide +kernel
private theorem sub_11340 : window 11340 5 := by decide +kernel
private theorem sub_11345 : window 11345 5 := by decide +kernel
private theorem sub_11350 : window 11350 5 := by decide +kernel
private theorem sub_11355 : window 11355 5 := by decide +kernel
private theorem sub_11360 : window 11360 5 := by decide +kernel
private theorem sub_11365 : window 11365 5 := by decide +kernel
private theorem sub_11370 : window 11370 5 := by decide +kernel
private theorem sub_11375 : window 11375 5 := by decide +kernel
private theorem sub_11380 : window 11380 5 := by decide +kernel
private theorem sub_11385 : window 11385 5 := by decide +kernel
private theorem sub_11390 : window 11390 5 := by decide +kernel
private theorem sub_11395 : window 11395 5 := by decide +kernel
private theorem sub_11400 : window 11400 5 := by decide +kernel
private theorem sub_11405 : window 11405 5 := by decide +kernel
private theorem sub_11410 : window 11410 5 := by decide +kernel
private theorem sub_11415 : window 11415 5 := by decide +kernel
private theorem sub_11420 : window 11420 5 := by decide +kernel
private theorem sub_11425 : window 11425 5 := by decide +kernel
private theorem sub_11430 : window 11430 5 := by decide +kernel
private theorem sub_11435 : window 11435 5 := by decide +kernel
private theorem sub_11440 : window 11440 5 := by decide +kernel
private theorem sub_11445 : window 11445 5 := by decide +kernel
private theorem sub_11450 : window 11450 5 := by decide +kernel
private theorem sub_11455 : window 11455 5 := by decide +kernel
private theorem sub_11460 : window 11460 5 := by decide +kernel
private theorem sub_11465 : window 11465 5 := by decide +kernel
private theorem sub_11470 : window 11470 5 := by decide +kernel
private theorem sub_11475 : window 11475 5 := by decide +kernel
private theorem sub_11480 : window 11480 5 := by decide +kernel
private theorem sub_11485 : window 11485 5 := by decide +kernel
private theorem sub_11490 : window 11490 5 := by decide +kernel
private theorem sub_11495 : window 11495 5 := by decide +kernel

theorem sweep_45 : window 11250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_11250 (window.add sub_11255 sub_11260))
    (window.add sub_11265 (window.add sub_11270 sub_11275)))
    (window.add (window.add sub_11280 (window.add sub_11285 sub_11290))
    (window.add sub_11295 (window.add sub_11300 sub_11305))))
    (window.add (window.add (window.add sub_11310 (window.add sub_11315 sub_11320))
    (window.add sub_11325 (window.add sub_11330 sub_11335)))
    (window.add (window.add sub_11340 (window.add sub_11345 sub_11350))
    (window.add (window.add sub_11355 sub_11360)
    (window.add sub_11365 sub_11370)))))
    (window.add (window.add (window.add (window.add sub_11375 (window.add sub_11380 sub_11385))
    (window.add sub_11390 (window.add sub_11395 sub_11400)))
    (window.add (window.add sub_11405 (window.add sub_11410 sub_11415))
    (window.add sub_11420 (window.add sub_11425 sub_11430))))
    (window.add (window.add (window.add sub_11435 (window.add sub_11440 sub_11445))
    (window.add sub_11450 (window.add sub_11455 sub_11460)))
    (window.add (window.add sub_11465 (window.add sub_11470 sub_11475))
    (window.add (window.add sub_11480 sub_11485)
    (window.add sub_11490 sub_11495))))))

end A211384AP19
#print axioms A211384AP19.sweep_45
