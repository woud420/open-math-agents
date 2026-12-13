import A211384MillionBatch10

/-! # Kernel checks with the generated lookup table for A211384 -/

namespace A211384Million
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

private theorem prefix501 : block hint lookup 325000 50500 = true := by
  exact extend (len:=500) prefix500 (by decide +kernel)

private theorem prefix502 : block hint lookup 325000 51000 = true := by
  exact extend (len:=500) prefix501 (by decide +kernel)

private theorem prefix503 : block hint lookup 325000 51500 = true := by
  exact extend (len:=500) prefix502 (by decide +kernel)

private theorem prefix504 : block hint lookup 325000 52000 = true := by
  exact extend (len:=500) prefix503 (by decide +kernel)

private theorem prefix505 : block hint lookup 325000 52500 = true := by
  exact extend (len:=500) prefix504 (by decide +kernel)

private theorem prefix506 : block hint lookup 325000 53000 = true := by
  exact extend (len:=500) prefix505 (by decide +kernel)

private theorem prefix507 : block hint lookup 325000 53500 = true := by
  exact extend (len:=500) prefix506 (by decide +kernel)

private theorem prefix508 : block hint lookup 325000 54000 = true := by
  exact extend (len:=500) prefix507 (by decide +kernel)

private theorem prefix509 : block hint lookup 325000 54500 = true := by
  exact extend (len:=500) prefix508 (by decide +kernel)

private theorem prefix510 : block hint lookup 325000 55000 = true := by
  exact extend (len:=500) prefix509 (by decide +kernel)

private theorem prefix511 : block hint lookup 325000 55500 = true := by
  exact extend (len:=500) prefix510 (by decide +kernel)

private theorem prefix512 : block hint lookup 325000 56000 = true := by
  exact extend (len:=500) prefix511 (by decide +kernel)

private theorem prefix513 : block hint lookup 325000 56500 = true := by
  exact extend (len:=500) prefix512 (by decide +kernel)

private theorem prefix514 : block hint lookup 325000 57000 = true := by
  exact extend (len:=500) prefix513 (by decide +kernel)

private theorem prefix515 : block hint lookup 325000 57500 = true := by
  exact extend (len:=500) prefix514 (by decide +kernel)

private theorem prefix516 : block hint lookup 325000 58000 = true := by
  exact extend (len:=500) prefix515 (by decide +kernel)

private theorem prefix517 : block hint lookup 325000 58500 = true := by
  exact extend (len:=500) prefix516 (by decide +kernel)

private theorem prefix518 : block hint lookup 325000 59000 = true := by
  exact extend (len:=500) prefix517 (by decide +kernel)

private theorem prefix519 : block hint lookup 325000 59500 = true := by
  exact extend (len:=500) prefix518 (by decide +kernel)

private theorem prefix520 : block hint lookup 325000 60000 = true := by
  exact extend (len:=500) prefix519 (by decide +kernel)

private theorem prefix521 : block hint lookup 325000 60500 = true := by
  exact extend (len:=500) prefix520 (by decide +kernel)

private theorem prefix522 : block hint lookup 325000 61000 = true := by
  exact extend (len:=500) prefix521 (by decide +kernel)

private theorem prefix523 : block hint lookup 325000 61500 = true := by
  exact extend (len:=500) prefix522 (by decide +kernel)

private theorem prefix524 : block hint lookup 325000 62000 = true := by
  exact extend (len:=500) prefix523 (by decide +kernel)

private theorem prefix525 : block hint lookup 325000 62500 = true := by
  exact extend (len:=500) prefix524 (by decide +kernel)

private theorem prefix526 : block hint lookup 325000 63000 = true := by
  exact extend (len:=500) prefix525 (by decide +kernel)

private theorem prefix527 : block hint lookup 325000 63500 = true := by
  exact extend (len:=500) prefix526 (by decide +kernel)

private theorem prefix528 : block hint lookup 325000 64000 = true := by
  exact extend (len:=500) prefix527 (by decide +kernel)

private theorem prefix529 : block hint lookup 325000 64500 = true := by
  exact extend (len:=500) prefix528 (by decide +kernel)

private theorem prefix530 : block hint lookup 325000 65000 = true := by
  exact extend (len:=500) prefix529 (by decide +kernel)

private theorem prefix531 : block hint lookup 325000 65500 = true := by
  exact extend (len:=500) prefix530 (by decide +kernel)

private theorem prefix532 : block hint lookup 325000 66000 = true := by
  exact extend (len:=500) prefix531 (by decide +kernel)

private theorem prefix533 : block hint lookup 325000 66500 = true := by
  exact extend (len:=500) prefix532 (by decide +kernel)

private theorem prefix534 : block hint lookup 325000 67000 = true := by
  exact extend (len:=500) prefix533 (by decide +kernel)

private theorem prefix535 : block hint lookup 325000 67500 = true := by
  exact extend (len:=500) prefix534 (by decide +kernel)

private theorem prefix536 : block hint lookup 325000 68000 = true := by
  exact extend (len:=500) prefix535 (by decide +kernel)

private theorem prefix537 : block hint lookup 325000 68500 = true := by
  exact extend (len:=500) prefix536 (by decide +kernel)

private theorem prefix538 : block hint lookup 325000 69000 = true := by
  exact extend (len:=500) prefix537 (by decide +kernel)

private theorem prefix539 : block hint lookup 325000 69500 = true := by
  exact extend (len:=500) prefix538 (by decide +kernel)

private theorem prefix540 : block hint lookup 325000 70000 = true := by
  exact extend (len:=500) prefix539 (by decide +kernel)

private theorem prefix541 : block hint lookup 325000 70500 = true := by
  exact extend (len:=500) prefix540 (by decide +kernel)

private theorem prefix542 : block hint lookup 325000 71000 = true := by
  exact extend (len:=500) prefix541 (by decide +kernel)

private theorem prefix543 : block hint lookup 325000 71500 = true := by
  exact extend (len:=500) prefix542 (by decide +kernel)

private theorem prefix544 : block hint lookup 325000 72000 = true := by
  exact extend (len:=500) prefix543 (by decide +kernel)

private theorem prefix545 : block hint lookup 325000 72500 = true := by
  exact extend (len:=500) prefix544 (by decide +kernel)

private theorem prefix546 : block hint lookup 325000 73000 = true := by
  exact extend (len:=500) prefix545 (by decide +kernel)

private theorem prefix547 : block hint lookup 325000 73500 = true := by
  exact extend (len:=500) prefix546 (by decide +kernel)

private theorem prefix548 : block hint lookup 325000 74000 = true := by
  exact extend (len:=500) prefix547 (by decide +kernel)

private theorem prefix549 : block hint lookup 325000 74500 = true := by
  exact extend (len:=500) prefix548 (by decide +kernel)

theorem prefix550 : block hint lookup 325000 75000 = true := by
  exact extend (len:=500) prefix549 (by decide +kernel)

end A211384Million
