import A211384ShortCrossHigh

/-!
# Each interior point on a steady grid inherits the row multiplier
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {t i j k x d : ℕ}

theorem interior_ratio (g : Grid t d) (ht : mult d t ≤ t-1)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (h : i*j=d) (hl : i*(t-1)<x) (hu : x < i*t) (hk : mult d t = k*mult i t) :
    mult j x = k := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := increasing hl
  have h₂ := increasing hu
  have hs : i≤d := h ▸ Nat.le_mul_of_pos_right _ hj
  have h₃ := increasing (Nat.mul_lt_mul_of_pos_left hl hj)
  have h₄ := increasing (Nat.mul_lt_mul_of_pos_left hu hj)
  rw [←mul_assoc,mul_comm j i,h] at h₃ h₄
  have h₅ := OMA.A211384.prime_increment t (by omega) g.2.1
  have h₆ : t-1 ≤ a (t-1) := increasing.id_le _
  rw [mult_eq i (t-1),g.2.2 i hi hs] at h₁
  rw [mult_eq i t] at h₂
  rw [mult_eq d (t-1),g.2.2 d (by omega) le_rfl] at h₃
  rw [mult_eq d t,h₅,mul_add,mul_one] at h₄
  have h₇ := Nat.mul_le_mul_left k h₁.le
  have h₈ := Nat.mul_le_mul_left k h₂.le
  rw [←mul_assoc,←hk] at h₇ h₈
  rw [h₅,mul_add,mul_one] at h₈
  have h₉ : t-1 < a x := by
    have hw := Nat.le_mul_of_pos_left (t-1) hi
    exact (hw.trans_lt hl).trans_le (increasing.id_le _)
  rcases lt_trichotomy (mult j x) k with h|h|h
  · have := Nat.mul_le_mul_right (a x) h
    rw [Nat.succ_mul,←mult_eq j x] at this
    omega
  · exact h
  have := Nat.mul_le_mul_right (a x) h
  rw [Nat.succ_mul,←mult_eq j x] at this
  omega

end A211384Short
#print axioms A211384Short.interior_ratio
