import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 480768 through 572927
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_1252 : window 1252 8 1624700000 := by decide +kernel
private theorem piece_1260 : window 1260 8 1624700000 := by decide +kernel
private theorem piece_1268 : window 1268 8 1624700000 := by decide +kernel
private theorem piece_1276 : window 1276 8 1624700000 := by decide +kernel
private theorem piece_1284 : window 1284 8 1624700000 := by decide +kernel
private theorem piece_1292 : window 1292 8 1624700000 := by decide +kernel
private theorem piece_1300 : window 1300 8 1624700000 := by decide +kernel
private theorem piece_1308 : window 1308 8 1624700000 := by decide +kernel
private theorem piece_1316 : window 1316 8 1624700000 := by decide +kernel
private theorem piece_1324 : window 1324 8 1624700000 := by decide +kernel
private theorem piece_1332 : window 1332 8 1624700000 := by decide +kernel
private theorem piece_1340 : window 1340 8 1624700000 := by decide +kernel
private theorem piece_1348 : window 1348 8 1624700000 := by decide +kernel
private theorem piece_1356 : window 1356 8 1624700000 := by decide +kernel
private theorem piece_1364 : window 1364 8 1624700000 := by decide +kernel
private theorem piece_1372 : window 1372 8 1624700000 := by decide +kernel
private theorem piece_1380 : window 1380 8 1624700000 := by decide +kernel
private theorem piece_1388 : window 1388 8 1624700000 := by decide +kernel
private theorem piece_1396 : window 1396 8 1624700000 := by decide +kernel
private theorem piece_1404 : window 1404 8 1624700000 := by decide +kernel
private theorem piece_1412 : window 1412 8 1624700000 := by decide +kernel
private theorem piece_1420 : window 1420 8 1624700000 := by decide +kernel
private theorem piece_1428 : window 1428 8 1624700000 := by decide +kernel
private theorem piece_1436 : window 1436 8 1624700000 := by decide +kernel
private theorem piece_1444 : window 1444 8 1624700000 := by decide +kernel
private theorem piece_1452 : window 1452 8 1624700000 := by decide +kernel
private theorem piece_1460 : window 1460 8 1624700000 := by decide +kernel
private theorem piece_1468 : window 1468 8 1624700000 := by decide +kernel
private theorem piece_1476 : window 1476 8 1624700000 := by decide +kernel
private theorem piece_1484 : window 1484 8 1624700000 := by decide +kernel

theorem strip_1252 : window 1252 240 1624700000 :=
  (window.add (window.add (window.add (window.add piece_1252 (window.add piece_1260 piece_1268))
    (window.add (window.add piece_1276 piece_1284)
    (window.add piece_1292 piece_1300)))
    (window.add (window.add (window.add piece_1308 piece_1316)
    (window.add piece_1324 piece_1332))
    (window.add (window.add piece_1340 piece_1348)
    (window.add piece_1356 piece_1364))))
    (window.add (window.add (window.add piece_1372 (window.add piece_1380 piece_1388))
    (window.add (window.add piece_1396 piece_1404)
    (window.add piece_1412 piece_1420)))
    (window.add (window.add (window.add piece_1428 piece_1436)
    (window.add piece_1444 piece_1452))
    (window.add (window.add piece_1460 piece_1468)
    (window.add piece_1476 piece_1484)))))

end A211384Bit19
#print axioms A211384Bit19.strip_1252
