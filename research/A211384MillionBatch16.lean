import A211384MillionLinks

/-! # Kernel checks with the generated lookup table for A211384 -/

namespace A211384Million
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

private theorem segment1 : A211384Million.sequence hint lookup seed 0 5 = true := by
  decide +kernel

private theorem segment2 : A211384Million.sequence hint lookup seed 0 10 = true := by
  exact link (len:=5) segment1 (by decide +kernel)

private theorem segment3 : A211384Million.sequence hint lookup seed 0 15 = true := by
  exact link (len:=5) segment2 (by decide +kernel)

private theorem segment4 : A211384Million.sequence hint lookup seed 0 20 = true := by
  exact link (len:=5) segment3 (by decide +kernel)

private theorem segment5 : A211384Million.sequence hint lookup seed 0 25 = true := by
  exact link (len:=5) segment4 (by decide +kernel)

private theorem segment6 : A211384Million.sequence hint lookup seed 0 30 = true := by
  exact link (len:=5) segment5 (by decide +kernel)

private theorem segment7 : A211384Million.sequence hint lookup seed 0 35 = true := by
  exact link (len:=5) segment6 (by decide +kernel)

private theorem segment8 : A211384Million.sequence hint lookup seed 0 40 = true := by
  exact link (len:=5) segment7 (by decide +kernel)

private theorem segment9 : A211384Million.sequence hint lookup seed 0 45 = true := by
  exact link (len:=5) segment8 (by decide +kernel)

private theorem segment10 : A211384Million.sequence hint lookup seed 0 50 = true := by
  exact link (len:=5) segment9 (by decide +kernel)

private theorem segment11 : A211384Million.sequence hint lookup seed 0 55 = true := by
  exact link (len:=5) segment10 (by decide +kernel)

private theorem segment12 : A211384Million.sequence hint lookup seed 0 60 = true := by
  exact link (len:=5) segment11 (by decide +kernel)

private theorem segment13 : A211384Million.sequence hint lookup seed 0 65 = true := by
  exact link (len:=5) segment12 (by decide +kernel)

private theorem segment14 : A211384Million.sequence hint lookup seed 0 70 = true := by
  exact link (len:=5) segment13 (by decide +kernel)

private theorem segment15 : A211384Million.sequence hint lookup seed 0 75 = true := by
  exact link (len:=5) segment14 (by decide +kernel)

private theorem segment16 : A211384Million.sequence hint lookup seed 0 80 = true := by
  exact link (len:=5) segment15 (by decide +kernel)

private theorem segment17 : A211384Million.sequence hint lookup seed 0 85 = true := by
  exact link (len:=5) segment16 (by decide +kernel)

private theorem segment18 : A211384Million.sequence hint lookup seed 0 90 = true := by
  exact link (len:=5) segment17 (by decide +kernel)

private theorem segment19 : A211384Million.sequence hint lookup seed 0 95 = true := by
  exact link (len:=5) segment18 (by decide +kernel)

private theorem segment20 : A211384Million.sequence hint lookup seed 0 100 = true := by
  exact link (len:=5) segment19 (by decide +kernel)

private theorem segment21 : A211384Million.sequence hint lookup seed 0 105 = true := by
  exact link (len:=5) segment20 (by decide +kernel)

private theorem segment22 : A211384Million.sequence hint lookup seed 0 110 = true := by
  exact link (len:=5) segment21 (by decide +kernel)

private theorem segment23 : A211384Million.sequence hint lookup seed 0 115 = true := by
  exact link (len:=5) segment22 (by decide +kernel)

private theorem segment24 : A211384Million.sequence hint lookup seed 0 120 = true := by
  exact link (len:=5) segment23 (by decide +kernel)

private theorem segment25 : A211384Million.sequence hint lookup seed 0 125 = true := by
  exact link (len:=5) segment24 (by decide +kernel)

private theorem segment26 : A211384Million.sequence hint lookup seed 0 130 = true := by
  exact link (len:=5) segment25 (by decide +kernel)

private theorem segment27 : A211384Million.sequence hint lookup seed 0 135 = true := by
  exact link (len:=5) segment26 (by decide +kernel)

private theorem segment28 : A211384Million.sequence hint lookup seed 0 140 = true := by
  exact link (len:=5) segment27 (by decide +kernel)

private theorem segment29 : A211384Million.sequence hint lookup seed 0 145 = true := by
  exact link (len:=5) segment28 (by decide +kernel)

private theorem segment30 : A211384Million.sequence hint lookup seed 0 150 = true := by
  exact link (len:=5) segment29 (by decide +kernel)

private theorem segment31 : A211384Million.sequence hint lookup seed 0 155 = true := by
  exact link (len:=5) segment30 (by decide +kernel)

private theorem segment32 : A211384Million.sequence hint lookup seed 0 160 = true := by
  exact link (len:=5) segment31 (by decide +kernel)

private theorem segment33 : A211384Million.sequence hint lookup seed 0 165 = true := by
  exact link (len:=5) segment32 (by decide +kernel)

private theorem segment34 : A211384Million.sequence hint lookup seed 0 170 = true := by
  exact link (len:=5) segment33 (by decide +kernel)

private theorem segment35 : A211384Million.sequence hint lookup seed 0 175 = true := by
  exact link (len:=5) segment34 (by decide +kernel)

private theorem segment36 : A211384Million.sequence hint lookup seed 0 180 = true := by
  exact link (len:=5) segment35 (by decide +kernel)

private theorem segment37 : A211384Million.sequence hint lookup seed 0 185 = true := by
  exact link (len:=5) segment36 (by decide +kernel)

private theorem segment38 : A211384Million.sequence hint lookup seed 0 190 = true := by
  exact link (len:=5) segment37 (by decide +kernel)

private theorem segment39 : A211384Million.sequence hint lookup seed 0 195 = true := by
  exact link (len:=5) segment38 (by decide +kernel)

private theorem segment40 : A211384Million.sequence hint lookup seed 0 200 = true := by
  exact link (len:=5) segment39 (by decide +kernel)

private theorem segment41 : A211384Million.sequence hint lookup seed 0 205 = true := by
  exact link (len:=5) segment40 (by decide +kernel)

private theorem segment42 : A211384Million.sequence hint lookup seed 0 210 = true := by
  exact link (len:=5) segment41 (by decide +kernel)

private theorem segment43 : A211384Million.sequence hint lookup seed 0 215 = true := by
  exact link (len:=5) segment42 (by decide +kernel)

private theorem segment44 : A211384Million.sequence hint lookup seed 0 220 = true := by
  exact link (len:=5) segment43 (by decide +kernel)

private theorem segment45 : A211384Million.sequence hint lookup seed 0 225 = true := by
  exact link (len:=5) segment44 (by decide +kernel)

private theorem segment46 : A211384Million.sequence hint lookup seed 0 230 = true := by
  exact link (len:=5) segment45 (by decide +kernel)

private theorem segment47 : A211384Million.sequence hint lookup seed 0 235 = true := by
  exact link (len:=5) segment46 (by decide +kernel)

private theorem segment48 : A211384Million.sequence hint lookup seed 0 240 = true := by
  exact link (len:=5) segment47 (by decide +kernel)

private theorem segment49 : A211384Million.sequence hint lookup seed 0 245 = true := by
  exact link (len:=5) segment48 (by decide +kernel)

theorem segment50 : A211384Million.sequence hint lookup seed 0 250 = true := by
  exact link (len:=5) segment49 (by decide +kernel)

end A211384Million
