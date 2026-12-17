import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 37500 through 44999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_1250 : window 1250 5 := by decide +kernel
private theorem sub_1255 : window 1255 5 := by decide +kernel
private theorem sub_1260 : window 1260 5 := by decide +kernel
private theorem sub_1265 : window 1265 5 := by decide +kernel
private theorem sub_1270 : window 1270 5 := by decide +kernel
private theorem sub_1275 : window 1275 5 := by decide +kernel
private theorem sub_1280 : window 1280 5 := by decide +kernel
private theorem sub_1285 : window 1285 5 := by decide +kernel
private theorem sub_1290 : window 1290 5 := by decide +kernel
private theorem sub_1295 : window 1295 5 := by decide +kernel
private theorem sub_1300 : window 1300 5 := by decide +kernel
private theorem sub_1305 : window 1305 5 := by decide +kernel
private theorem sub_1310 : window 1310 5 := by decide +kernel
private theorem sub_1315 : window 1315 5 := by decide +kernel
private theorem sub_1320 : window 1320 5 := by decide +kernel
private theorem sub_1325 : window 1325 5 := by decide +kernel
private theorem sub_1330 : window 1330 5 := by decide +kernel
private theorem sub_1335 : window 1335 5 := by decide +kernel
private theorem sub_1340 : window 1340 5 := by decide +kernel
private theorem sub_1345 : window 1345 5 := by decide +kernel
private theorem sub_1350 : window 1350 5 := by decide +kernel
private theorem sub_1355 : window 1355 5 := by decide +kernel
private theorem sub_1360 : window 1360 5 := by decide +kernel
private theorem sub_1365 : window 1365 5 := by decide +kernel
private theorem sub_1370 : window 1370 5 := by decide +kernel
private theorem sub_1375 : window 1375 5 := by decide +kernel
private theorem sub_1380 : window 1380 5 := by decide +kernel
private theorem sub_1385 : window 1385 5 := by decide +kernel
private theorem sub_1390 : window 1390 5 := by decide +kernel
private theorem sub_1395 : window 1395 5 := by decide +kernel
private theorem sub_1400 : window 1400 5 := by decide +kernel
private theorem sub_1405 : window 1405 5 := by decide +kernel
private theorem sub_1410 : window 1410 5 := by decide +kernel
private theorem sub_1415 : window 1415 5 := by decide +kernel
private theorem sub_1420 : window 1420 5 := by decide +kernel
private theorem sub_1425 : window 1425 5 := by decide +kernel
private theorem sub_1430 : window 1430 5 := by decide +kernel
private theorem sub_1435 : window 1435 5 := by decide +kernel
private theorem sub_1440 : window 1440 5 := by decide +kernel
private theorem sub_1445 : window 1445 5 := by decide +kernel
private theorem sub_1450 : window 1450 5 := by decide +kernel
private theorem sub_1455 : window 1455 5 := by decide +kernel
private theorem sub_1460 : window 1460 5 := by decide +kernel
private theorem sub_1465 : window 1465 5 := by decide +kernel
private theorem sub_1470 : window 1470 5 := by decide +kernel
private theorem sub_1475 : window 1475 5 := by decide +kernel
private theorem sub_1480 : window 1480 5 := by decide +kernel
private theorem sub_1485 : window 1485 5 := by decide +kernel
private theorem sub_1490 : window 1490 5 := by decide +kernel
private theorem sub_1495 : window 1495 5 := by decide +kernel

theorem sweep_5 : window 1250 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_1250 (window.add sub_1255 sub_1260))
    (window.add sub_1265 (window.add sub_1270 sub_1275)))
    (window.add (window.add sub_1280 (window.add sub_1285 sub_1290))
    (window.add sub_1295 (window.add sub_1300 sub_1305))))
    (window.add (window.add (window.add sub_1310 (window.add sub_1315 sub_1320))
    (window.add sub_1325 (window.add sub_1330 sub_1335)))
    (window.add (window.add sub_1340 (window.add sub_1345 sub_1350))
    (window.add (window.add sub_1355 sub_1360)
    (window.add sub_1365 sub_1370)))))
    (window.add (window.add (window.add (window.add sub_1375 (window.add sub_1380 sub_1385))
    (window.add sub_1390 (window.add sub_1395 sub_1400)))
    (window.add (window.add sub_1405 (window.add sub_1410 sub_1415))
    (window.add sub_1420 (window.add sub_1425 sub_1430))))
    (window.add (window.add (window.add sub_1435 (window.add sub_1440 sub_1445))
    (window.add sub_1450 (window.add sub_1455 sub_1460)))
    (window.add (window.add sub_1465 (window.add sub_1470 sub_1475))
    (window.add (window.add sub_1480 sub_1485)
    (window.add sub_1490 sub_1495))))))

end A211384AP19
#print axioms A211384AP19.sweep_5
