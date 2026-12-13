import A211384MillionLinks

/-! # Kernel checks with the generated lookup table for A211384 -/

namespace A211384Million
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

private theorem segment51 : A211384Million.sequence hint lookup seed 250 5 = true := by
  decide +kernel

private theorem segment52 : A211384Million.sequence hint lookup seed 250 10 = true := by
  exact link (len:=5) segment51 (by decide +kernel)

private theorem segment53 : A211384Million.sequence hint lookup seed 250 15 = true := by
  exact link (len:=5) segment52 (by decide +kernel)

private theorem segment54 : A211384Million.sequence hint lookup seed 250 20 = true := by
  exact link (len:=5) segment53 (by decide +kernel)

private theorem segment55 : A211384Million.sequence hint lookup seed 250 25 = true := by
  exact link (len:=5) segment54 (by decide +kernel)

private theorem segment56 : A211384Million.sequence hint lookup seed 250 30 = true := by
  exact link (len:=5) segment55 (by decide +kernel)

private theorem segment57 : A211384Million.sequence hint lookup seed 250 35 = true := by
  exact link (len:=5) segment56 (by decide +kernel)

private theorem segment58 : A211384Million.sequence hint lookup seed 250 40 = true := by
  exact link (len:=5) segment57 (by decide +kernel)

private theorem segment59 : A211384Million.sequence hint lookup seed 250 45 = true := by
  exact link (len:=5) segment58 (by decide +kernel)

private theorem segment60 : A211384Million.sequence hint lookup seed 250 50 = true := by
  exact link (len:=5) segment59 (by decide +kernel)

private theorem segment61 : A211384Million.sequence hint lookup seed 250 55 = true := by
  exact link (len:=5) segment60 (by decide +kernel)

private theorem segment62 : A211384Million.sequence hint lookup seed 250 60 = true := by
  exact link (len:=5) segment61 (by decide +kernel)

private theorem segment63 : A211384Million.sequence hint lookup seed 250 65 = true := by
  exact link (len:=5) segment62 (by decide +kernel)

private theorem segment64 : A211384Million.sequence hint lookup seed 250 70 = true := by
  exact link (len:=5) segment63 (by decide +kernel)

private theorem segment65 : A211384Million.sequence hint lookup seed 250 75 = true := by
  exact link (len:=5) segment64 (by decide +kernel)

private theorem segment66 : A211384Million.sequence hint lookup seed 250 80 = true := by
  exact link (len:=5) segment65 (by decide +kernel)

private theorem segment67 : A211384Million.sequence hint lookup seed 250 85 = true := by
  exact link (len:=5) segment66 (by decide +kernel)

private theorem segment68 : A211384Million.sequence hint lookup seed 250 90 = true := by
  exact link (len:=5) segment67 (by decide +kernel)

private theorem segment69 : A211384Million.sequence hint lookup seed 250 95 = true := by
  exact link (len:=5) segment68 (by decide +kernel)

private theorem segment70 : A211384Million.sequence hint lookup seed 250 100 = true := by
  exact link (len:=5) segment69 (by decide +kernel)

private theorem segment71 : A211384Million.sequence hint lookup seed 250 105 = true := by
  exact link (len:=5) segment70 (by decide +kernel)

private theorem segment72 : A211384Million.sequence hint lookup seed 250 110 = true := by
  exact link (len:=5) segment71 (by decide +kernel)

private theorem segment73 : A211384Million.sequence hint lookup seed 250 115 = true := by
  exact link (len:=5) segment72 (by decide +kernel)

private theorem segment74 : A211384Million.sequence hint lookup seed 250 120 = true := by
  exact link (len:=5) segment73 (by decide +kernel)

private theorem segment75 : A211384Million.sequence hint lookup seed 250 125 = true := by
  exact link (len:=5) segment74 (by decide +kernel)

private theorem segment76 : A211384Million.sequence hint lookup seed 250 130 = true := by
  exact link (len:=5) segment75 (by decide +kernel)

private theorem segment77 : A211384Million.sequence hint lookup seed 250 135 = true := by
  exact link (len:=5) segment76 (by decide +kernel)

private theorem segment78 : A211384Million.sequence hint lookup seed 250 140 = true := by
  exact link (len:=5) segment77 (by decide +kernel)

private theorem segment79 : A211384Million.sequence hint lookup seed 250 145 = true := by
  exact link (len:=5) segment78 (by decide +kernel)

private theorem segment80 : A211384Million.sequence hint lookup seed 250 150 = true := by
  exact link (len:=5) segment79 (by decide +kernel)

private theorem segment81 : A211384Million.sequence hint lookup seed 250 155 = true := by
  exact link (len:=5) segment80 (by decide +kernel)

private theorem segment82 : A211384Million.sequence hint lookup seed 250 160 = true := by
  exact link (len:=5) segment81 (by decide +kernel)

private theorem segment83 : A211384Million.sequence hint lookup seed 250 165 = true := by
  exact link (len:=5) segment82 (by decide +kernel)

private theorem segment84 : A211384Million.sequence hint lookup seed 250 170 = true := by
  exact link (len:=5) segment83 (by decide +kernel)

private theorem segment85 : A211384Million.sequence hint lookup seed 250 175 = true := by
  exact link (len:=5) segment84 (by decide +kernel)

private theorem segment86 : A211384Million.sequence hint lookup seed 250 180 = true := by
  exact link (len:=5) segment85 (by decide +kernel)

private theorem segment87 : A211384Million.sequence hint lookup seed 250 185 = true := by
  exact link (len:=5) segment86 (by decide +kernel)

private theorem segment88 : A211384Million.sequence hint lookup seed 250 190 = true := by
  exact link (len:=5) segment87 (by decide +kernel)

private theorem segment89 : A211384Million.sequence hint lookup seed 250 195 = true := by
  exact link (len:=5) segment88 (by decide +kernel)

private theorem segment90 : A211384Million.sequence hint lookup seed 250 200 = true := by
  exact link (len:=5) segment89 (by decide +kernel)

private theorem segment91 : A211384Million.sequence hint lookup seed 250 205 = true := by
  exact link (len:=5) segment90 (by decide +kernel)

private theorem segment92 : A211384Million.sequence hint lookup seed 250 210 = true := by
  exact link (len:=5) segment91 (by decide +kernel)

private theorem segment93 : A211384Million.sequence hint lookup seed 250 215 = true := by
  exact link (len:=5) segment92 (by decide +kernel)

private theorem segment94 : A211384Million.sequence hint lookup seed 250 220 = true := by
  exact link (len:=5) segment93 (by decide +kernel)

private theorem segment95 : A211384Million.sequence hint lookup seed 250 225 = true := by
  exact link (len:=5) segment94 (by decide +kernel)

private theorem segment96 : A211384Million.sequence hint lookup seed 250 230 = true := by
  exact link (len:=5) segment95 (by decide +kernel)

private theorem segment97 : A211384Million.sequence hint lookup seed 250 235 = true := by
  exact link (len:=5) segment96 (by decide +kernel)

private theorem segment98 : A211384Million.sequence hint lookup seed 250 240 = true := by
  exact link (len:=5) segment97 (by decide +kernel)

private theorem segment99 : A211384Million.sequence hint lookup seed 250 245 = true := by
  exact link (len:=5) segment98 (by decide +kernel)

theorem segment100 : A211384Million.sequence hint lookup seed 250 250 = true := by
  exact link (len:=5) segment99 (by decide +kernel)

end A211384Million
