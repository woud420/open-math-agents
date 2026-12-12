import A211384Table

/-! # Kernel checks for the prefix and the 125 blocks of 500 steps -/

namespace A211384Table
open A211384Certificate
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem extend {s i len : ℕ} (h : block hint lookup s i = true)
    (h' : block hint lookup (s+i) len = true) : block hint lookup s (i+len) = true := by
  induction len with
  | zero => exact h
  | succ j ih =>
    rw [block,Bool.and_eq_true] at h'
    rw [Nat.add_succ,block,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

private theorem link {s i len : ℕ} (h : A211384Certificate.sequence hint lookup seed s i = true)
    (h' : A211384Certificate.sequence hint lookup seed (s+i) len = true) :
    A211384Certificate.sequence hint lookup seed s (i+len) = true := by
  induction len with
  | zero => exact h
  | succ j ih =>
    rw [A211384Certificate.sequence,Bool.and_eq_true] at h'
    rw [Nat.add_succ,A211384Certificate.sequence,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

private theorem prefix1 : block hint lookup 50000 500 = true := by
  decide +kernel

private theorem prefix2 : block hint lookup 50000 1000 = true := by
  exact extend (len:=500) prefix1 (by decide +kernel)

private theorem prefix3 : block hint lookup 50000 1500 = true := by
  exact extend (len:=500) prefix2 (by decide +kernel)

private theorem prefix4 : block hint lookup 50000 2000 = true := by
  exact extend (len:=500) prefix3 (by decide +kernel)

private theorem prefix5 : block hint lookup 50000 2500 = true := by
  exact extend (len:=500) prefix4 (by decide +kernel)

private theorem prefix6 : block hint lookup 50000 3000 = true := by
  exact extend (len:=500) prefix5 (by decide +kernel)

private theorem prefix7 : block hint lookup 50000 3500 = true := by
  exact extend (len:=500) prefix6 (by decide +kernel)

private theorem prefix8 : block hint lookup 50000 4000 = true := by
  exact extend (len:=500) prefix7 (by decide +kernel)

private theorem prefix9 : block hint lookup 50000 4500 = true := by
  exact extend (len:=500) prefix8 (by decide +kernel)

private theorem prefix10 : block hint lookup 50000 5000 = true := by
  exact extend (len:=500) prefix9 (by decide +kernel)

private theorem prefix11 : block hint lookup 50000 5500 = true := by
  exact extend (len:=500) prefix10 (by decide +kernel)

private theorem prefix12 : block hint lookup 50000 6000 = true := by
  exact extend (len:=500) prefix11 (by decide +kernel)

private theorem prefix13 : block hint lookup 50000 6500 = true := by
  exact extend (len:=500) prefix12 (by decide +kernel)

private theorem prefix14 : block hint lookup 50000 7000 = true := by
  exact extend (len:=500) prefix13 (by decide +kernel)

private theorem prefix15 : block hint lookup 50000 7500 = true := by
  exact extend (len:=500) prefix14 (by decide +kernel)

private theorem prefix16 : block hint lookup 50000 8000 = true := by
  exact extend (len:=500) prefix15 (by decide +kernel)

private theorem prefix17 : block hint lookup 50000 8500 = true := by
  exact extend (len:=500) prefix16 (by decide +kernel)

private theorem prefix18 : block hint lookup 50000 9000 = true := by
  exact extend (len:=500) prefix17 (by decide +kernel)

private theorem prefix19 : block hint lookup 50000 9500 = true := by
  exact extend (len:=500) prefix18 (by decide +kernel)

private theorem prefix20 : block hint lookup 50000 10000 = true := by
  exact extend (len:=500) prefix19 (by decide +kernel)

private theorem prefix21 : block hint lookup 50000 10500 = true := by
  exact extend (len:=500) prefix20 (by decide +kernel)

private theorem prefix22 : block hint lookup 50000 11000 = true := by
  exact extend (len:=500) prefix21 (by decide +kernel)

private theorem prefix23 : block hint lookup 50000 11500 = true := by
  exact extend (len:=500) prefix22 (by decide +kernel)

private theorem prefix24 : block hint lookup 50000 12000 = true := by
  exact extend (len:=500) prefix23 (by decide +kernel)

theorem prefix25 : block hint lookup 50000 12500 = true := by
  exact extend (len:=500) prefix24 (by decide +kernel)

private theorem segment1 : A211384Certificate.sequence hint lookup seed 0 5 = true := by
  decide +kernel

private theorem segment2 : A211384Certificate.sequence hint lookup seed 0 10 = true := by
  exact link (len:=5) segment1 (by decide +kernel)

private theorem segment3 : A211384Certificate.sequence hint lookup seed 0 15 = true := by
  exact link (len:=5) segment2 (by decide +kernel)

private theorem segment4 : A211384Certificate.sequence hint lookup seed 0 20 = true := by
  exact link (len:=5) segment3 (by decide +kernel)

private theorem segment5 : A211384Certificate.sequence hint lookup seed 0 25 = true := by
  exact link (len:=5) segment4 (by decide +kernel)

private theorem segment6 : A211384Certificate.sequence hint lookup seed 0 30 = true := by
  exact link (len:=5) segment5 (by decide +kernel)

private theorem segment7 : A211384Certificate.sequence hint lookup seed 0 35 = true := by
  exact link (len:=5) segment6 (by decide +kernel)

private theorem segment8 : A211384Certificate.sequence hint lookup seed 0 40 = true := by
  exact link (len:=5) segment7 (by decide +kernel)

private theorem segment9 : A211384Certificate.sequence hint lookup seed 0 45 = true := by
  exact link (len:=5) segment8 (by decide +kernel)

private theorem segment10 : A211384Certificate.sequence hint lookup seed 0 50 = true := by
  exact link (len:=5) segment9 (by decide +kernel)

private theorem segment11 : A211384Certificate.sequence hint lookup seed 0 55 = true := by
  exact link (len:=5) segment10 (by decide +kernel)

private theorem segment12 : A211384Certificate.sequence hint lookup seed 0 60 = true := by
  exact link (len:=5) segment11 (by decide +kernel)

private theorem segment13 : A211384Certificate.sequence hint lookup seed 0 65 = true := by
  exact link (len:=5) segment12 (by decide +kernel)

private theorem segment14 : A211384Certificate.sequence hint lookup seed 0 70 = true := by
  exact link (len:=5) segment13 (by decide +kernel)

private theorem segment15 : A211384Certificate.sequence hint lookup seed 0 75 = true := by
  exact link (len:=5) segment14 (by decide +kernel)

private theorem segment16 : A211384Certificate.sequence hint lookup seed 0 80 = true := by
  exact link (len:=5) segment15 (by decide +kernel)

private theorem segment17 : A211384Certificate.sequence hint lookup seed 0 85 = true := by
  exact link (len:=5) segment16 (by decide +kernel)

private theorem segment18 : A211384Certificate.sequence hint lookup seed 0 90 = true := by
  exact link (len:=5) segment17 (by decide +kernel)

private theorem segment19 : A211384Certificate.sequence hint lookup seed 0 95 = true := by
  exact link (len:=5) segment18 (by decide +kernel)

private theorem segment20 : A211384Certificate.sequence hint lookup seed 0 100 = true := by
  exact link (len:=5) segment19 (by decide +kernel)

private theorem segment21 : A211384Certificate.sequence hint lookup seed 0 105 = true := by
  exact link (len:=5) segment20 (by decide +kernel)

private theorem segment22 : A211384Certificate.sequence hint lookup seed 0 110 = true := by
  exact link (len:=5) segment21 (by decide +kernel)

private theorem segment23 : A211384Certificate.sequence hint lookup seed 0 115 = true := by
  exact link (len:=5) segment22 (by decide +kernel)

private theorem segment24 : A211384Certificate.sequence hint lookup seed 0 120 = true := by
  exact link (len:=5) segment23 (by decide +kernel)

theorem segment25 : A211384Certificate.sequence hint lookup seed 0 125 = true := by
  exact link (len:=5) segment24 (by decide +kernel)

end A211384Table
