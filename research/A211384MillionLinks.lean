import A211384MillionData

/-! # Kernel checks with the generated lookup table for A211384 -/

namespace A211384Million
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

theorem extend {s i len : ℕ} (h : block hint lookup s i = true)
    (h' : block hint lookup (s+i) len = true) : block hint lookup s (i+len) = true := by
  induction len with
  | zero => exact h
  | succ j ih =>
    rw [block,Bool.and_eq_true] at h'
    rw [Nat.add_succ,block,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

theorem link {s i len : ℕ} (h : A211384Million.sequence hint lookup seed s i = true)
    (h' : A211384Million.sequence hint lookup seed (s+i) len = true) :
    A211384Million.sequence hint lookup seed s (i+len) = true := by
  induction len with
  | zero => exact h
  | succ j ih =>
    rw [A211384Million.sequence,Bool.and_eq_true] at h'
    rw [Nat.add_succ,A211384Million.sequence,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

end A211384Million
