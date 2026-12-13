import A211384MillionLinks

/-! # Kernel checks with the generated lookup table for A211384 -/

namespace A211384Million
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

private theorem prefix1 : block hint lookup 125000 500 = true := by
  decide +kernel

private theorem prefix2 : block hint lookup 125000 1000 = true := by
  exact extend (len:=500) prefix1 (by decide +kernel)

private theorem prefix3 : block hint lookup 125000 1500 = true := by
  exact extend (len:=500) prefix2 (by decide +kernel)

private theorem prefix4 : block hint lookup 125000 2000 = true := by
  exact extend (len:=500) prefix3 (by decide +kernel)

private theorem prefix5 : block hint lookup 125000 2500 = true := by
  exact extend (len:=500) prefix4 (by decide +kernel)

private theorem prefix6 : block hint lookup 125000 3000 = true := by
  exact extend (len:=500) prefix5 (by decide +kernel)

private theorem prefix7 : block hint lookup 125000 3500 = true := by
  exact extend (len:=500) prefix6 (by decide +kernel)

private theorem prefix8 : block hint lookup 125000 4000 = true := by
  exact extend (len:=500) prefix7 (by decide +kernel)

private theorem prefix9 : block hint lookup 125000 4500 = true := by
  exact extend (len:=500) prefix8 (by decide +kernel)

private theorem prefix10 : block hint lookup 125000 5000 = true := by
  exact extend (len:=500) prefix9 (by decide +kernel)

private theorem prefix11 : block hint lookup 125000 5500 = true := by
  exact extend (len:=500) prefix10 (by decide +kernel)

private theorem prefix12 : block hint lookup 125000 6000 = true := by
  exact extend (len:=500) prefix11 (by decide +kernel)

private theorem prefix13 : block hint lookup 125000 6500 = true := by
  exact extend (len:=500) prefix12 (by decide +kernel)

private theorem prefix14 : block hint lookup 125000 7000 = true := by
  exact extend (len:=500) prefix13 (by decide +kernel)

private theorem prefix15 : block hint lookup 125000 7500 = true := by
  exact extend (len:=500) prefix14 (by decide +kernel)

private theorem prefix16 : block hint lookup 125000 8000 = true := by
  exact extend (len:=500) prefix15 (by decide +kernel)

private theorem prefix17 : block hint lookup 125000 8500 = true := by
  exact extend (len:=500) prefix16 (by decide +kernel)

private theorem prefix18 : block hint lookup 125000 9000 = true := by
  exact extend (len:=500) prefix17 (by decide +kernel)

private theorem prefix19 : block hint lookup 125000 9500 = true := by
  exact extend (len:=500) prefix18 (by decide +kernel)

private theorem prefix20 : block hint lookup 125000 10000 = true := by
  exact extend (len:=500) prefix19 (by decide +kernel)

private theorem prefix21 : block hint lookup 125000 10500 = true := by
  exact extend (len:=500) prefix20 (by decide +kernel)

private theorem prefix22 : block hint lookup 125000 11000 = true := by
  exact extend (len:=500) prefix21 (by decide +kernel)

private theorem prefix23 : block hint lookup 125000 11500 = true := by
  exact extend (len:=500) prefix22 (by decide +kernel)

private theorem prefix24 : block hint lookup 125000 12000 = true := by
  exact extend (len:=500) prefix23 (by decide +kernel)

private theorem prefix25 : block hint lookup 125000 12500 = true := by
  exact extend (len:=500) prefix24 (by decide +kernel)

private theorem prefix26 : block hint lookup 125000 13000 = true := by
  exact extend (len:=500) prefix25 (by decide +kernel)

private theorem prefix27 : block hint lookup 125000 13500 = true := by
  exact extend (len:=500) prefix26 (by decide +kernel)

private theorem prefix28 : block hint lookup 125000 14000 = true := by
  exact extend (len:=500) prefix27 (by decide +kernel)

private theorem prefix29 : block hint lookup 125000 14500 = true := by
  exact extend (len:=500) prefix28 (by decide +kernel)

private theorem prefix30 : block hint lookup 125000 15000 = true := by
  exact extend (len:=500) prefix29 (by decide +kernel)

private theorem prefix31 : block hint lookup 125000 15500 = true := by
  exact extend (len:=500) prefix30 (by decide +kernel)

private theorem prefix32 : block hint lookup 125000 16000 = true := by
  exact extend (len:=500) prefix31 (by decide +kernel)

private theorem prefix33 : block hint lookup 125000 16500 = true := by
  exact extend (len:=500) prefix32 (by decide +kernel)

private theorem prefix34 : block hint lookup 125000 17000 = true := by
  exact extend (len:=500) prefix33 (by decide +kernel)

private theorem prefix35 : block hint lookup 125000 17500 = true := by
  exact extend (len:=500) prefix34 (by decide +kernel)

private theorem prefix36 : block hint lookup 125000 18000 = true := by
  exact extend (len:=500) prefix35 (by decide +kernel)

private theorem prefix37 : block hint lookup 125000 18500 = true := by
  exact extend (len:=500) prefix36 (by decide +kernel)

private theorem prefix38 : block hint lookup 125000 19000 = true := by
  exact extend (len:=500) prefix37 (by decide +kernel)

private theorem prefix39 : block hint lookup 125000 19500 = true := by
  exact extend (len:=500) prefix38 (by decide +kernel)

private theorem prefix40 : block hint lookup 125000 20000 = true := by
  exact extend (len:=500) prefix39 (by decide +kernel)

private theorem prefix41 : block hint lookup 125000 20500 = true := by
  exact extend (len:=500) prefix40 (by decide +kernel)

private theorem prefix42 : block hint lookup 125000 21000 = true := by
  exact extend (len:=500) prefix41 (by decide +kernel)

private theorem prefix43 : block hint lookup 125000 21500 = true := by
  exact extend (len:=500) prefix42 (by decide +kernel)

private theorem prefix44 : block hint lookup 125000 22000 = true := by
  exact extend (len:=500) prefix43 (by decide +kernel)

private theorem prefix45 : block hint lookup 125000 22500 = true := by
  exact extend (len:=500) prefix44 (by decide +kernel)

private theorem prefix46 : block hint lookup 125000 23000 = true := by
  exact extend (len:=500) prefix45 (by decide +kernel)

private theorem prefix47 : block hint lookup 125000 23500 = true := by
  exact extend (len:=500) prefix46 (by decide +kernel)

private theorem prefix48 : block hint lookup 125000 24000 = true := by
  exact extend (len:=500) prefix47 (by decide +kernel)

private theorem prefix49 : block hint lookup 125000 24500 = true := by
  exact extend (len:=500) prefix48 (by decide +kernel)

theorem prefix50 : block hint lookup 125000 25000 = true := by
  exact extend (len:=500) prefix49 (by decide +kernel)

end A211384Million
