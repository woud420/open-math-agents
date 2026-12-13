import A211384MillionLinks

/-! # Kernel checks with the generated lookup table for A211384 -/

namespace A211384Million
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

private theorem segment151 : A211384Million.sequence hint lookup seed 750 5 = true := by
  decide +kernel

private theorem segment152 : A211384Million.sequence hint lookup seed 750 10 = true := by
  exact link (len:=5) segment151 (by decide +kernel)

private theorem segment153 : A211384Million.sequence hint lookup seed 750 15 = true := by
  exact link (len:=5) segment152 (by decide +kernel)

private theorem segment154 : A211384Million.sequence hint lookup seed 750 20 = true := by
  exact link (len:=5) segment153 (by decide +kernel)

private theorem segment155 : A211384Million.sequence hint lookup seed 750 25 = true := by
  exact link (len:=5) segment154 (by decide +kernel)

private theorem segment156 : A211384Million.sequence hint lookup seed 750 30 = true := by
  exact link (len:=5) segment155 (by decide +kernel)

private theorem segment157 : A211384Million.sequence hint lookup seed 750 35 = true := by
  exact link (len:=5) segment156 (by decide +kernel)

private theorem segment158 : A211384Million.sequence hint lookup seed 750 40 = true := by
  exact link (len:=5) segment157 (by decide +kernel)

private theorem segment159 : A211384Million.sequence hint lookup seed 750 45 = true := by
  exact link (len:=5) segment158 (by decide +kernel)

private theorem segment160 : A211384Million.sequence hint lookup seed 750 50 = true := by
  exact link (len:=5) segment159 (by decide +kernel)

private theorem segment161 : A211384Million.sequence hint lookup seed 750 55 = true := by
  exact link (len:=5) segment160 (by decide +kernel)

private theorem segment162 : A211384Million.sequence hint lookup seed 750 60 = true := by
  exact link (len:=5) segment161 (by decide +kernel)

private theorem segment163 : A211384Million.sequence hint lookup seed 750 65 = true := by
  exact link (len:=5) segment162 (by decide +kernel)

private theorem segment164 : A211384Million.sequence hint lookup seed 750 70 = true := by
  exact link (len:=5) segment163 (by decide +kernel)

private theorem segment165 : A211384Million.sequence hint lookup seed 750 75 = true := by
  exact link (len:=5) segment164 (by decide +kernel)

private theorem segment166 : A211384Million.sequence hint lookup seed 750 80 = true := by
  exact link (len:=5) segment165 (by decide +kernel)

private theorem segment167 : A211384Million.sequence hint lookup seed 750 85 = true := by
  exact link (len:=5) segment166 (by decide +kernel)

private theorem segment168 : A211384Million.sequence hint lookup seed 750 90 = true := by
  exact link (len:=5) segment167 (by decide +kernel)

private theorem segment169 : A211384Million.sequence hint lookup seed 750 95 = true := by
  exact link (len:=5) segment168 (by decide +kernel)

private theorem segment170 : A211384Million.sequence hint lookup seed 750 100 = true := by
  exact link (len:=5) segment169 (by decide +kernel)

private theorem segment171 : A211384Million.sequence hint lookup seed 750 105 = true := by
  exact link (len:=5) segment170 (by decide +kernel)

private theorem segment172 : A211384Million.sequence hint lookup seed 750 110 = true := by
  exact link (len:=5) segment171 (by decide +kernel)

private theorem segment173 : A211384Million.sequence hint lookup seed 750 115 = true := by
  exact link (len:=5) segment172 (by decide +kernel)

private theorem segment174 : A211384Million.sequence hint lookup seed 750 120 = true := by
  exact link (len:=5) segment173 (by decide +kernel)

private theorem segment175 : A211384Million.sequence hint lookup seed 750 125 = true := by
  exact link (len:=5) segment174 (by decide +kernel)

private theorem segment176 : A211384Million.sequence hint lookup seed 750 130 = true := by
  exact link (len:=5) segment175 (by decide +kernel)

private theorem segment177 : A211384Million.sequence hint lookup seed 750 135 = true := by
  exact link (len:=5) segment176 (by decide +kernel)

private theorem segment178 : A211384Million.sequence hint lookup seed 750 140 = true := by
  exact link (len:=5) segment177 (by decide +kernel)

private theorem segment179 : A211384Million.sequence hint lookup seed 750 145 = true := by
  exact link (len:=5) segment178 (by decide +kernel)

private theorem segment180 : A211384Million.sequence hint lookup seed 750 150 = true := by
  exact link (len:=5) segment179 (by decide +kernel)

private theorem segment181 : A211384Million.sequence hint lookup seed 750 155 = true := by
  exact link (len:=5) segment180 (by decide +kernel)

private theorem segment182 : A211384Million.sequence hint lookup seed 750 160 = true := by
  exact link (len:=5) segment181 (by decide +kernel)

private theorem segment183 : A211384Million.sequence hint lookup seed 750 165 = true := by
  exact link (len:=5) segment182 (by decide +kernel)

private theorem segment184 : A211384Million.sequence hint lookup seed 750 170 = true := by
  exact link (len:=5) segment183 (by decide +kernel)

private theorem segment185 : A211384Million.sequence hint lookup seed 750 175 = true := by
  exact link (len:=5) segment184 (by decide +kernel)

private theorem segment186 : A211384Million.sequence hint lookup seed 750 180 = true := by
  exact link (len:=5) segment185 (by decide +kernel)

private theorem segment187 : A211384Million.sequence hint lookup seed 750 185 = true := by
  exact link (len:=5) segment186 (by decide +kernel)

private theorem segment188 : A211384Million.sequence hint lookup seed 750 190 = true := by
  exact link (len:=5) segment187 (by decide +kernel)

private theorem segment189 : A211384Million.sequence hint lookup seed 750 195 = true := by
  exact link (len:=5) segment188 (by decide +kernel)

private theorem segment190 : A211384Million.sequence hint lookup seed 750 200 = true := by
  exact link (len:=5) segment189 (by decide +kernel)

private theorem segment191 : A211384Million.sequence hint lookup seed 750 205 = true := by
  exact link (len:=5) segment190 (by decide +kernel)

private theorem segment192 : A211384Million.sequence hint lookup seed 750 210 = true := by
  exact link (len:=5) segment191 (by decide +kernel)

private theorem segment193 : A211384Million.sequence hint lookup seed 750 215 = true := by
  exact link (len:=5) segment192 (by decide +kernel)

private theorem segment194 : A211384Million.sequence hint lookup seed 750 220 = true := by
  exact link (len:=5) segment193 (by decide +kernel)

private theorem segment195 : A211384Million.sequence hint lookup seed 750 225 = true := by
  exact link (len:=5) segment194 (by decide +kernel)

private theorem segment196 : A211384Million.sequence hint lookup seed 750 230 = true := by
  exact link (len:=5) segment195 (by decide +kernel)

private theorem segment197 : A211384Million.sequence hint lookup seed 750 235 = true := by
  exact link (len:=5) segment196 (by decide +kernel)

private theorem segment198 : A211384Million.sequence hint lookup seed 750 240 = true := by
  exact link (len:=5) segment197 (by decide +kernel)

private theorem segment199 : A211384Million.sequence hint lookup seed 750 245 = true := by
  exact link (len:=5) segment198 (by decide +kernel)

theorem segment200 : A211384Million.sequence hint lookup seed 750 250 = true := by
  exact link (len:=5) segment199 (by decide +kernel)

end A211384Million
