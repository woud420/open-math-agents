import A211384MillionLinks

/-! # Kernel checks with the generated lookup table for A211384 -/

namespace A211384Million
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

private theorem segment101 : A211384Million.sequence hint lookup seed 500 5 = true := by
  decide +kernel

private theorem segment102 : A211384Million.sequence hint lookup seed 500 10 = true := by
  exact link (len:=5) segment101 (by decide +kernel)

private theorem segment103 : A211384Million.sequence hint lookup seed 500 15 = true := by
  exact link (len:=5) segment102 (by decide +kernel)

private theorem segment104 : A211384Million.sequence hint lookup seed 500 20 = true := by
  exact link (len:=5) segment103 (by decide +kernel)

private theorem segment105 : A211384Million.sequence hint lookup seed 500 25 = true := by
  exact link (len:=5) segment104 (by decide +kernel)

private theorem segment106 : A211384Million.sequence hint lookup seed 500 30 = true := by
  exact link (len:=5) segment105 (by decide +kernel)

private theorem segment107 : A211384Million.sequence hint lookup seed 500 35 = true := by
  exact link (len:=5) segment106 (by decide +kernel)

private theorem segment108 : A211384Million.sequence hint lookup seed 500 40 = true := by
  exact link (len:=5) segment107 (by decide +kernel)

private theorem segment109 : A211384Million.sequence hint lookup seed 500 45 = true := by
  exact link (len:=5) segment108 (by decide +kernel)

private theorem segment110 : A211384Million.sequence hint lookup seed 500 50 = true := by
  exact link (len:=5) segment109 (by decide +kernel)

private theorem segment111 : A211384Million.sequence hint lookup seed 500 55 = true := by
  exact link (len:=5) segment110 (by decide +kernel)

private theorem segment112 : A211384Million.sequence hint lookup seed 500 60 = true := by
  exact link (len:=5) segment111 (by decide +kernel)

private theorem segment113 : A211384Million.sequence hint lookup seed 500 65 = true := by
  exact link (len:=5) segment112 (by decide +kernel)

private theorem segment114 : A211384Million.sequence hint lookup seed 500 70 = true := by
  exact link (len:=5) segment113 (by decide +kernel)

private theorem segment115 : A211384Million.sequence hint lookup seed 500 75 = true := by
  exact link (len:=5) segment114 (by decide +kernel)

private theorem segment116 : A211384Million.sequence hint lookup seed 500 80 = true := by
  exact link (len:=5) segment115 (by decide +kernel)

private theorem segment117 : A211384Million.sequence hint lookup seed 500 85 = true := by
  exact link (len:=5) segment116 (by decide +kernel)

private theorem segment118 : A211384Million.sequence hint lookup seed 500 90 = true := by
  exact link (len:=5) segment117 (by decide +kernel)

private theorem segment119 : A211384Million.sequence hint lookup seed 500 95 = true := by
  exact link (len:=5) segment118 (by decide +kernel)

private theorem segment120 : A211384Million.sequence hint lookup seed 500 100 = true := by
  exact link (len:=5) segment119 (by decide +kernel)

private theorem segment121 : A211384Million.sequence hint lookup seed 500 105 = true := by
  exact link (len:=5) segment120 (by decide +kernel)

private theorem segment122 : A211384Million.sequence hint lookup seed 500 110 = true := by
  exact link (len:=5) segment121 (by decide +kernel)

private theorem segment123 : A211384Million.sequence hint lookup seed 500 115 = true := by
  exact link (len:=5) segment122 (by decide +kernel)

private theorem segment124 : A211384Million.sequence hint lookup seed 500 120 = true := by
  exact link (len:=5) segment123 (by decide +kernel)

private theorem segment125 : A211384Million.sequence hint lookup seed 500 125 = true := by
  exact link (len:=5) segment124 (by decide +kernel)

private theorem segment126 : A211384Million.sequence hint lookup seed 500 130 = true := by
  exact link (len:=5) segment125 (by decide +kernel)

private theorem segment127 : A211384Million.sequence hint lookup seed 500 135 = true := by
  exact link (len:=5) segment126 (by decide +kernel)

private theorem segment128 : A211384Million.sequence hint lookup seed 500 140 = true := by
  exact link (len:=5) segment127 (by decide +kernel)

private theorem segment129 : A211384Million.sequence hint lookup seed 500 145 = true := by
  exact link (len:=5) segment128 (by decide +kernel)

private theorem segment130 : A211384Million.sequence hint lookup seed 500 150 = true := by
  exact link (len:=5) segment129 (by decide +kernel)

private theorem segment131 : A211384Million.sequence hint lookup seed 500 155 = true := by
  exact link (len:=5) segment130 (by decide +kernel)

private theorem segment132 : A211384Million.sequence hint lookup seed 500 160 = true := by
  exact link (len:=5) segment131 (by decide +kernel)

private theorem segment133 : A211384Million.sequence hint lookup seed 500 165 = true := by
  exact link (len:=5) segment132 (by decide +kernel)

private theorem segment134 : A211384Million.sequence hint lookup seed 500 170 = true := by
  exact link (len:=5) segment133 (by decide +kernel)

private theorem segment135 : A211384Million.sequence hint lookup seed 500 175 = true := by
  exact link (len:=5) segment134 (by decide +kernel)

private theorem segment136 : A211384Million.sequence hint lookup seed 500 180 = true := by
  exact link (len:=5) segment135 (by decide +kernel)

private theorem segment137 : A211384Million.sequence hint lookup seed 500 185 = true := by
  exact link (len:=5) segment136 (by decide +kernel)

private theorem segment138 : A211384Million.sequence hint lookup seed 500 190 = true := by
  exact link (len:=5) segment137 (by decide +kernel)

private theorem segment139 : A211384Million.sequence hint lookup seed 500 195 = true := by
  exact link (len:=5) segment138 (by decide +kernel)

private theorem segment140 : A211384Million.sequence hint lookup seed 500 200 = true := by
  exact link (len:=5) segment139 (by decide +kernel)

private theorem segment141 : A211384Million.sequence hint lookup seed 500 205 = true := by
  exact link (len:=5) segment140 (by decide +kernel)

private theorem segment142 : A211384Million.sequence hint lookup seed 500 210 = true := by
  exact link (len:=5) segment141 (by decide +kernel)

private theorem segment143 : A211384Million.sequence hint lookup seed 500 215 = true := by
  exact link (len:=5) segment142 (by decide +kernel)

private theorem segment144 : A211384Million.sequence hint lookup seed 500 220 = true := by
  exact link (len:=5) segment143 (by decide +kernel)

private theorem segment145 : A211384Million.sequence hint lookup seed 500 225 = true := by
  exact link (len:=5) segment144 (by decide +kernel)

private theorem segment146 : A211384Million.sequence hint lookup seed 500 230 = true := by
  exact link (len:=5) segment145 (by decide +kernel)

private theorem segment147 : A211384Million.sequence hint lookup seed 500 235 = true := by
  exact link (len:=5) segment146 (by decide +kernel)

private theorem segment148 : A211384Million.sequence hint lookup seed 500 240 = true := by
  exact link (len:=5) segment147 (by decide +kernel)

private theorem segment149 : A211384Million.sequence hint lookup seed 500 245 = true := by
  exact link (len:=5) segment148 (by decide +kernel)

theorem segment150 : A211384Million.sequence hint lookup seed 500 250 = true := by
  exact link (len:=5) segment149 (by decide +kernel)

end A211384Million
