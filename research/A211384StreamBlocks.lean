import A211384StreamData

/-! # Kernel checks for the prefix and the 250 blocks of 500 steps -/

namespace A211384Stream
set_option maxRecDepth 30000
set_option maxHeartbeats 14000000

private theorem extend {s i len : ℕ} (h : block hint lookup s i = true)
    (h' : block hint lookup (s+i) len = true) : block hint lookup s (i+len) = true := by
  induction len with
  | zero => exact h
  | succ j ih =>
    rw [block,Bool.and_eq_true] at h'
    rw [Nat.add_succ,block,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

private theorem link {s i len : ℕ} (h : A211384Stream.sequence hint lookup seed s i = true)
    (h' : A211384Stream.sequence hint lookup seed (s+i) len = true) :
    A211384Stream.sequence hint lookup seed s (i+len) = true := by
  induction len with
  | zero => exact h
  | succ j ih =>
    rw [A211384Stream.sequence,Bool.and_eq_true] at h'
    rw [Nat.add_succ,A211384Stream.sequence,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

private theorem prefix1 : block hint lookup 62500 500 = true := by
  decide +kernel

private theorem prefix2 : block hint lookup 62500 1000 = true := by
  exact extend (len:=500) prefix1 (by decide +kernel)

private theorem prefix3 : block hint lookup 62500 1500 = true := by
  exact extend (len:=500) prefix2 (by decide +kernel)

private theorem prefix4 : block hint lookup 62500 2000 = true := by
  exact extend (len:=500) prefix3 (by decide +kernel)

private theorem prefix5 : block hint lookup 62500 2500 = true := by
  exact extend (len:=500) prefix4 (by decide +kernel)

private theorem prefix6 : block hint lookup 62500 3000 = true := by
  exact extend (len:=500) prefix5 (by decide +kernel)

private theorem prefix7 : block hint lookup 62500 3500 = true := by
  exact extend (len:=500) prefix6 (by decide +kernel)

private theorem prefix8 : block hint lookup 62500 4000 = true := by
  exact extend (len:=500) prefix7 (by decide +kernel)

private theorem prefix9 : block hint lookup 62500 4500 = true := by
  exact extend (len:=500) prefix8 (by decide +kernel)

private theorem prefix10 : block hint lookup 62500 5000 = true := by
  exact extend (len:=500) prefix9 (by decide +kernel)

private theorem prefix11 : block hint lookup 62500 5500 = true := by
  exact extend (len:=500) prefix10 (by decide +kernel)

private theorem prefix12 : block hint lookup 62500 6000 = true := by
  exact extend (len:=500) prefix11 (by decide +kernel)

private theorem prefix13 : block hint lookup 62500 6500 = true := by
  exact extend (len:=500) prefix12 (by decide +kernel)

private theorem prefix14 : block hint lookup 62500 7000 = true := by
  exact extend (len:=500) prefix13 (by decide +kernel)

private theorem prefix15 : block hint lookup 62500 7500 = true := by
  exact extend (len:=500) prefix14 (by decide +kernel)

private theorem prefix16 : block hint lookup 62500 8000 = true := by
  exact extend (len:=500) prefix15 (by decide +kernel)

private theorem prefix17 : block hint lookup 62500 8500 = true := by
  exact extend (len:=500) prefix16 (by decide +kernel)

private theorem prefix18 : block hint lookup 62500 9000 = true := by
  exact extend (len:=500) prefix17 (by decide +kernel)

private theorem prefix19 : block hint lookup 62500 9500 = true := by
  exact extend (len:=500) prefix18 (by decide +kernel)

private theorem prefix20 : block hint lookup 62500 10000 = true := by
  exact extend (len:=500) prefix19 (by decide +kernel)

private theorem prefix21 : block hint lookup 62500 10500 = true := by
  exact extend (len:=500) prefix20 (by decide +kernel)

private theorem prefix22 : block hint lookup 62500 11000 = true := by
  exact extend (len:=500) prefix21 (by decide +kernel)

private theorem prefix23 : block hint lookup 62500 11500 = true := by
  exact extend (len:=500) prefix22 (by decide +kernel)

private theorem prefix24 : block hint lookup 62500 12000 = true := by
  exact extend (len:=500) prefix23 (by decide +kernel)

private theorem prefix25 : block hint lookup 62500 12500 = true := by
  exact extend (len:=500) prefix24 (by decide +kernel)

private theorem prefix26 : block hint lookup 62500 13000 = true := by
  exact extend (len:=500) prefix25 (by decide +kernel)

private theorem prefix27 : block hint lookup 62500 13500 = true := by
  exact extend (len:=500) prefix26 (by decide +kernel)

private theorem prefix28 : block hint lookup 62500 14000 = true := by
  exact extend (len:=500) prefix27 (by decide +kernel)

private theorem prefix29 : block hint lookup 62500 14500 = true := by
  exact extend (len:=500) prefix28 (by decide +kernel)

private theorem prefix30 : block hint lookup 62500 15000 = true := by
  exact extend (len:=500) prefix29 (by decide +kernel)

private theorem prefix31 : block hint lookup 62500 15500 = true := by
  exact extend (len:=500) prefix30 (by decide +kernel)

private theorem prefix32 : block hint lookup 62500 16000 = true := by
  exact extend (len:=500) prefix31 (by decide +kernel)

private theorem prefix33 : block hint lookup 62500 16500 = true := by
  exact extend (len:=500) prefix32 (by decide +kernel)

private theorem prefix34 : block hint lookup 62500 17000 = true := by
  exact extend (len:=500) prefix33 (by decide +kernel)

private theorem prefix35 : block hint lookup 62500 17500 = true := by
  exact extend (len:=500) prefix34 (by decide +kernel)

private theorem prefix36 : block hint lookup 62500 18000 = true := by
  exact extend (len:=500) prefix35 (by decide +kernel)

private theorem prefix37 : block hint lookup 62500 18500 = true := by
  exact extend (len:=500) prefix36 (by decide +kernel)

private theorem prefix38 : block hint lookup 62500 19000 = true := by
  exact extend (len:=500) prefix37 (by decide +kernel)

private theorem prefix39 : block hint lookup 62500 19500 = true := by
  exact extend (len:=500) prefix38 (by decide +kernel)

private theorem prefix40 : block hint lookup 62500 20000 = true := by
  exact extend (len:=500) prefix39 (by decide +kernel)

private theorem prefix41 : block hint lookup 62500 20500 = true := by
  exact extend (len:=500) prefix40 (by decide +kernel)

private theorem prefix42 : block hint lookup 62500 21000 = true := by
  exact extend (len:=500) prefix41 (by decide +kernel)

private theorem prefix43 : block hint lookup 62500 21500 = true := by
  exact extend (len:=500) prefix42 (by decide +kernel)

private theorem prefix44 : block hint lookup 62500 22000 = true := by
  exact extend (len:=500) prefix43 (by decide +kernel)

private theorem prefix45 : block hint lookup 62500 22500 = true := by
  exact extend (len:=500) prefix44 (by decide +kernel)

private theorem prefix46 : block hint lookup 62500 23000 = true := by
  exact extend (len:=500) prefix45 (by decide +kernel)

private theorem prefix47 : block hint lookup 62500 23500 = true := by
  exact extend (len:=500) prefix46 (by decide +kernel)

private theorem prefix48 : block hint lookup 62500 24000 = true := by
  exact extend (len:=500) prefix47 (by decide +kernel)

private theorem prefix49 : block hint lookup 62500 24500 = true := by
  exact extend (len:=500) prefix48 (by decide +kernel)

private theorem prefix50 : block hint lookup 62500 25000 = true := by
  exact extend (len:=500) prefix49 (by decide +kernel)

private theorem prefix51 : block hint lookup 62500 25500 = true := by
  exact extend (len:=500) prefix50 (by decide +kernel)

private theorem prefix52 : block hint lookup 62500 26000 = true := by
  exact extend (len:=500) prefix51 (by decide +kernel)

private theorem prefix53 : block hint lookup 62500 26500 = true := by
  exact extend (len:=500) prefix52 (by decide +kernel)

private theorem prefix54 : block hint lookup 62500 27000 = true := by
  exact extend (len:=500) prefix53 (by decide +kernel)

private theorem prefix55 : block hint lookup 62500 27500 = true := by
  exact extend (len:=500) prefix54 (by decide +kernel)

private theorem prefix56 : block hint lookup 62500 28000 = true := by
  exact extend (len:=500) prefix55 (by decide +kernel)

private theorem prefix57 : block hint lookup 62500 28500 = true := by
  exact extend (len:=500) prefix56 (by decide +kernel)

private theorem prefix58 : block hint lookup 62500 29000 = true := by
  exact extend (len:=500) prefix57 (by decide +kernel)

private theorem prefix59 : block hint lookup 62500 29500 = true := by
  exact extend (len:=500) prefix58 (by decide +kernel)

private theorem prefix60 : block hint lookup 62500 30000 = true := by
  exact extend (len:=500) prefix59 (by decide +kernel)

private theorem prefix61 : block hint lookup 62500 30500 = true := by
  exact extend (len:=500) prefix60 (by decide +kernel)

private theorem prefix62 : block hint lookup 62500 31000 = true := by
  exact extend (len:=500) prefix61 (by decide +kernel)

private theorem prefix63 : block hint lookup 62500 31500 = true := by
  exact extend (len:=500) prefix62 (by decide +kernel)

private theorem prefix64 : block hint lookup 62500 32000 = true := by
  exact extend (len:=500) prefix63 (by decide +kernel)

private theorem prefix65 : block hint lookup 62500 32500 = true := by
  exact extend (len:=500) prefix64 (by decide +kernel)

private theorem prefix66 : block hint lookup 62500 33000 = true := by
  exact extend (len:=500) prefix65 (by decide +kernel)

private theorem prefix67 : block hint lookup 62500 33500 = true := by
  exact extend (len:=500) prefix66 (by decide +kernel)

private theorem prefix68 : block hint lookup 62500 34000 = true := by
  exact extend (len:=500) prefix67 (by decide +kernel)

private theorem prefix69 : block hint lookup 62500 34500 = true := by
  exact extend (len:=500) prefix68 (by decide +kernel)

private theorem prefix70 : block hint lookup 62500 35000 = true := by
  exact extend (len:=500) prefix69 (by decide +kernel)

private theorem prefix71 : block hint lookup 62500 35500 = true := by
  exact extend (len:=500) prefix70 (by decide +kernel)

private theorem prefix72 : block hint lookup 62500 36000 = true := by
  exact extend (len:=500) prefix71 (by decide +kernel)

private theorem prefix73 : block hint lookup 62500 36500 = true := by
  exact extend (len:=500) prefix72 (by decide +kernel)

private theorem prefix74 : block hint lookup 62500 37000 = true := by
  exact extend (len:=500) prefix73 (by decide +kernel)

private theorem prefix75 : block hint lookup 62500 37500 = true := by
  exact extend (len:=500) prefix74 (by decide +kernel)

private theorem prefix76 : block hint lookup 62500 38000 = true := by
  exact extend (len:=500) prefix75 (by decide +kernel)

private theorem prefix77 : block hint lookup 62500 38500 = true := by
  exact extend (len:=500) prefix76 (by decide +kernel)

private theorem prefix78 : block hint lookup 62500 39000 = true := by
  exact extend (len:=500) prefix77 (by decide +kernel)

private theorem prefix79 : block hint lookup 62500 39500 = true := by
  exact extend (len:=500) prefix78 (by decide +kernel)

private theorem prefix80 : block hint lookup 62500 40000 = true := by
  exact extend (len:=500) prefix79 (by decide +kernel)

private theorem prefix81 : block hint lookup 62500 40500 = true := by
  exact extend (len:=500) prefix80 (by decide +kernel)

private theorem prefix82 : block hint lookup 62500 41000 = true := by
  exact extend (len:=500) prefix81 (by decide +kernel)

private theorem prefix83 : block hint lookup 62500 41500 = true := by
  exact extend (len:=500) prefix82 (by decide +kernel)

private theorem prefix84 : block hint lookup 62500 42000 = true := by
  exact extend (len:=500) prefix83 (by decide +kernel)

private theorem prefix85 : block hint lookup 62500 42500 = true := by
  exact extend (len:=500) prefix84 (by decide +kernel)

private theorem prefix86 : block hint lookup 62500 43000 = true := by
  exact extend (len:=500) prefix85 (by decide +kernel)

private theorem prefix87 : block hint lookup 62500 43500 = true := by
  exact extend (len:=500) prefix86 (by decide +kernel)

private theorem prefix88 : block hint lookup 62500 44000 = true := by
  exact extend (len:=500) prefix87 (by decide +kernel)

private theorem prefix89 : block hint lookup 62500 44500 = true := by
  exact extend (len:=500) prefix88 (by decide +kernel)

private theorem prefix90 : block hint lookup 62500 45000 = true := by
  exact extend (len:=500) prefix89 (by decide +kernel)

private theorem prefix91 : block hint lookup 62500 45500 = true := by
  exact extend (len:=500) prefix90 (by decide +kernel)

private theorem prefix92 : block hint lookup 62500 46000 = true := by
  exact extend (len:=500) prefix91 (by decide +kernel)

private theorem prefix93 : block hint lookup 62500 46500 = true := by
  exact extend (len:=500) prefix92 (by decide +kernel)

private theorem prefix94 : block hint lookup 62500 47000 = true := by
  exact extend (len:=500) prefix93 (by decide +kernel)

private theorem prefix95 : block hint lookup 62500 47500 = true := by
  exact extend (len:=500) prefix94 (by decide +kernel)

private theorem prefix96 : block hint lookup 62500 48000 = true := by
  exact extend (len:=500) prefix95 (by decide +kernel)

private theorem prefix97 : block hint lookup 62500 48500 = true := by
  exact extend (len:=500) prefix96 (by decide +kernel)

private theorem prefix98 : block hint lookup 62500 49000 = true := by
  exact extend (len:=500) prefix97 (by decide +kernel)

private theorem prefix99 : block hint lookup 62500 49500 = true := by
  exact extend (len:=500) prefix98 (by decide +kernel)

private theorem prefix100 : block hint lookup 62500 50000 = true := by
  exact extend (len:=500) prefix99 (by decide +kernel)

private theorem prefix101 : block hint lookup 62500 50500 = true := by
  exact extend (len:=500) prefix100 (by decide +kernel)

private theorem prefix102 : block hint lookup 62500 51000 = true := by
  exact extend (len:=500) prefix101 (by decide +kernel)

private theorem prefix103 : block hint lookup 62500 51500 = true := by
  exact extend (len:=500) prefix102 (by decide +kernel)

private theorem prefix104 : block hint lookup 62500 52000 = true := by
  exact extend (len:=500) prefix103 (by decide +kernel)

private theorem prefix105 : block hint lookup 62500 52500 = true := by
  exact extend (len:=500) prefix104 (by decide +kernel)

private theorem prefix106 : block hint lookup 62500 53000 = true := by
  exact extend (len:=500) prefix105 (by decide +kernel)

private theorem prefix107 : block hint lookup 62500 53500 = true := by
  exact extend (len:=500) prefix106 (by decide +kernel)

private theorem prefix108 : block hint lookup 62500 54000 = true := by
  exact extend (len:=500) prefix107 (by decide +kernel)

private theorem prefix109 : block hint lookup 62500 54500 = true := by
  exact extend (len:=500) prefix108 (by decide +kernel)

private theorem prefix110 : block hint lookup 62500 55000 = true := by
  exact extend (len:=500) prefix109 (by decide +kernel)

private theorem prefix111 : block hint lookup 62500 55500 = true := by
  exact extend (len:=500) prefix110 (by decide +kernel)

private theorem prefix112 : block hint lookup 62500 56000 = true := by
  exact extend (len:=500) prefix111 (by decide +kernel)

private theorem prefix113 : block hint lookup 62500 56500 = true := by
  exact extend (len:=500) prefix112 (by decide +kernel)

private theorem prefix114 : block hint lookup 62500 57000 = true := by
  exact extend (len:=500) prefix113 (by decide +kernel)

private theorem prefix115 : block hint lookup 62500 57500 = true := by
  exact extend (len:=500) prefix114 (by decide +kernel)

private theorem prefix116 : block hint lookup 62500 58000 = true := by
  exact extend (len:=500) prefix115 (by decide +kernel)

private theorem prefix117 : block hint lookup 62500 58500 = true := by
  exact extend (len:=500) prefix116 (by decide +kernel)

private theorem prefix118 : block hint lookup 62500 59000 = true := by
  exact extend (len:=500) prefix117 (by decide +kernel)

private theorem prefix119 : block hint lookup 62500 59500 = true := by
  exact extend (len:=500) prefix118 (by decide +kernel)

private theorem prefix120 : block hint lookup 62500 60000 = true := by
  exact extend (len:=500) prefix119 (by decide +kernel)

private theorem prefix121 : block hint lookup 62500 60500 = true := by
  exact extend (len:=500) prefix120 (by decide +kernel)

private theorem prefix122 : block hint lookup 62500 61000 = true := by
  exact extend (len:=500) prefix121 (by decide +kernel)

private theorem prefix123 : block hint lookup 62500 61500 = true := by
  exact extend (len:=500) prefix122 (by decide +kernel)

private theorem prefix124 : block hint lookup 62500 62000 = true := by
  exact extend (len:=500) prefix123 (by decide +kernel)

theorem prefix125 : block hint lookup 62500 62500 = true := by
  exact extend (len:=500) prefix124 (by decide +kernel)

private theorem segment1 : A211384Stream.sequence hint lookup seed 0 5 = true := by
  decide +kernel

private theorem segment2 : A211384Stream.sequence hint lookup seed 0 10 = true := by
  exact link (len:=5) segment1 (by decide +kernel)

private theorem segment3 : A211384Stream.sequence hint lookup seed 0 15 = true := by
  exact link (len:=5) segment2 (by decide +kernel)

private theorem segment4 : A211384Stream.sequence hint lookup seed 0 20 = true := by
  exact link (len:=5) segment3 (by decide +kernel)

private theorem segment5 : A211384Stream.sequence hint lookup seed 0 25 = true := by
  exact link (len:=5) segment4 (by decide +kernel)

private theorem segment6 : A211384Stream.sequence hint lookup seed 0 30 = true := by
  exact link (len:=5) segment5 (by decide +kernel)

private theorem segment7 : A211384Stream.sequence hint lookup seed 0 35 = true := by
  exact link (len:=5) segment6 (by decide +kernel)

private theorem segment8 : A211384Stream.sequence hint lookup seed 0 40 = true := by
  exact link (len:=5) segment7 (by decide +kernel)

private theorem segment9 : A211384Stream.sequence hint lookup seed 0 45 = true := by
  exact link (len:=5) segment8 (by decide +kernel)

private theorem segment10 : A211384Stream.sequence hint lookup seed 0 50 = true := by
  exact link (len:=5) segment9 (by decide +kernel)

private theorem segment11 : A211384Stream.sequence hint lookup seed 0 55 = true := by
  exact link (len:=5) segment10 (by decide +kernel)

private theorem segment12 : A211384Stream.sequence hint lookup seed 0 60 = true := by
  exact link (len:=5) segment11 (by decide +kernel)

private theorem segment13 : A211384Stream.sequence hint lookup seed 0 65 = true := by
  exact link (len:=5) segment12 (by decide +kernel)

private theorem segment14 : A211384Stream.sequence hint lookup seed 0 70 = true := by
  exact link (len:=5) segment13 (by decide +kernel)

private theorem segment15 : A211384Stream.sequence hint lookup seed 0 75 = true := by
  exact link (len:=5) segment14 (by decide +kernel)

private theorem segment16 : A211384Stream.sequence hint lookup seed 0 80 = true := by
  exact link (len:=5) segment15 (by decide +kernel)

private theorem segment17 : A211384Stream.sequence hint lookup seed 0 85 = true := by
  exact link (len:=5) segment16 (by decide +kernel)

private theorem segment18 : A211384Stream.sequence hint lookup seed 0 90 = true := by
  exact link (len:=5) segment17 (by decide +kernel)

private theorem segment19 : A211384Stream.sequence hint lookup seed 0 95 = true := by
  exact link (len:=5) segment18 (by decide +kernel)

private theorem segment20 : A211384Stream.sequence hint lookup seed 0 100 = true := by
  exact link (len:=5) segment19 (by decide +kernel)

private theorem segment21 : A211384Stream.sequence hint lookup seed 0 105 = true := by
  exact link (len:=5) segment20 (by decide +kernel)

private theorem segment22 : A211384Stream.sequence hint lookup seed 0 110 = true := by
  exact link (len:=5) segment21 (by decide +kernel)

private theorem segment23 : A211384Stream.sequence hint lookup seed 0 115 = true := by
  exact link (len:=5) segment22 (by decide +kernel)

private theorem segment24 : A211384Stream.sequence hint lookup seed 0 120 = true := by
  exact link (len:=5) segment23 (by decide +kernel)

private theorem segment25 : A211384Stream.sequence hint lookup seed 0 125 = true := by
  exact link (len:=5) segment24 (by decide +kernel)

private theorem segment26 : A211384Stream.sequence hint lookup seed 0 130 = true := by
  exact link (len:=5) segment25 (by decide +kernel)

private theorem segment27 : A211384Stream.sequence hint lookup seed 0 135 = true := by
  exact link (len:=5) segment26 (by decide +kernel)

private theorem segment28 : A211384Stream.sequence hint lookup seed 0 140 = true := by
  exact link (len:=5) segment27 (by decide +kernel)

private theorem segment29 : A211384Stream.sequence hint lookup seed 0 145 = true := by
  exact link (len:=5) segment28 (by decide +kernel)

private theorem segment30 : A211384Stream.sequence hint lookup seed 0 150 = true := by
  exact link (len:=5) segment29 (by decide +kernel)

private theorem segment31 : A211384Stream.sequence hint lookup seed 0 155 = true := by
  exact link (len:=5) segment30 (by decide +kernel)

private theorem segment32 : A211384Stream.sequence hint lookup seed 0 160 = true := by
  exact link (len:=5) segment31 (by decide +kernel)

private theorem segment33 : A211384Stream.sequence hint lookup seed 0 165 = true := by
  exact link (len:=5) segment32 (by decide +kernel)

private theorem segment34 : A211384Stream.sequence hint lookup seed 0 170 = true := by
  exact link (len:=5) segment33 (by decide +kernel)

private theorem segment35 : A211384Stream.sequence hint lookup seed 0 175 = true := by
  exact link (len:=5) segment34 (by decide +kernel)

private theorem segment36 : A211384Stream.sequence hint lookup seed 0 180 = true := by
  exact link (len:=5) segment35 (by decide +kernel)

private theorem segment37 : A211384Stream.sequence hint lookup seed 0 185 = true := by
  exact link (len:=5) segment36 (by decide +kernel)

private theorem segment38 : A211384Stream.sequence hint lookup seed 0 190 = true := by
  exact link (len:=5) segment37 (by decide +kernel)

private theorem segment39 : A211384Stream.sequence hint lookup seed 0 195 = true := by
  exact link (len:=5) segment38 (by decide +kernel)

private theorem segment40 : A211384Stream.sequence hint lookup seed 0 200 = true := by
  exact link (len:=5) segment39 (by decide +kernel)

private theorem segment41 : A211384Stream.sequence hint lookup seed 0 205 = true := by
  exact link (len:=5) segment40 (by decide +kernel)

private theorem segment42 : A211384Stream.sequence hint lookup seed 0 210 = true := by
  exact link (len:=5) segment41 (by decide +kernel)

private theorem segment43 : A211384Stream.sequence hint lookup seed 0 215 = true := by
  exact link (len:=5) segment42 (by decide +kernel)

private theorem segment44 : A211384Stream.sequence hint lookup seed 0 220 = true := by
  exact link (len:=5) segment43 (by decide +kernel)

private theorem segment45 : A211384Stream.sequence hint lookup seed 0 225 = true := by
  exact link (len:=5) segment44 (by decide +kernel)

private theorem segment46 : A211384Stream.sequence hint lookup seed 0 230 = true := by
  exact link (len:=5) segment45 (by decide +kernel)

private theorem segment47 : A211384Stream.sequence hint lookup seed 0 235 = true := by
  exact link (len:=5) segment46 (by decide +kernel)

private theorem segment48 : A211384Stream.sequence hint lookup seed 0 240 = true := by
  exact link (len:=5) segment47 (by decide +kernel)

private theorem segment49 : A211384Stream.sequence hint lookup seed 0 245 = true := by
  exact link (len:=5) segment48 (by decide +kernel)

theorem segment50 : A211384Stream.sequence hint lookup seed 0 250 = true := by
  exact link (len:=5) segment49 (by decide +kernel)

end A211384Stream
