import A211384DilationConsecutive

/-!
# A quantitative gcd bound at every earlier row
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y i t q j c z : ℕ}

theorem LightPair.column_bound (h : LightPair x y) (ho : y≤x)
    (hi : 0 < i) (ht : i < y) (hg : 1 < incrementAt y)
    (hz : z=x ∨ z=x-1) :
    let P := incrementAt x*incrementAt y
    P*a i + P*(y-i+1)*((a z).gcd (a i)) ≤ a y*((a z).gcd (a i)) := by
  intro P
  have hx := h.left
  have hy := h.right
  have h₀ : 0<x := by omega
  have h₁ : mult y x*P ≤ a y := gap_upper (show 0<x-1 by omega) (by omega)
    le_rfl h.small
  have h₂ := (Nat.mul_le_mul_right P (h.past ho ht hg)).trans h₁
  have h₃ : P*mult i x + P*(y-i+1) ≤ a y := by
    rw [←mul_add,mul_comm,←add_assoc]
    exact h₂
  have hz₀ : 0<z := by omega
  have h₅ := gcd_floor hi hz₀
  rw [Nat.gcd_comm] at h₅
  by_cases hh : a i ≤ mult i x * (a z).gcd (a i)
  · have h₆ := Nat.mul_le_mul_left P hh
    rw [←mul_assoc] at h₆
    exact (add_le_add_left h₆ _).trans (by rw [←add_mul];exact Nat.mul_le_mul_right _ h₃)
  have h₆ : mult i x<mult i z := Nat.lt_of_mul_lt_mul_right ((lt_of_not_ge hh).trans_le h₅)
  rcases hz with rfl|rfl
  · omega
  have h₇ := increasing (Nat.mul_lt_mul_of_pos_left (show x-1<x by omega) hi)
  rw [mult_eq i (x-1),mult_eq i x] at h₇
  have h₈ := Nat.mul_le_mul_right (a (x-1)) h₆
  rw [Nat.succ_mul] at h₈
  have h₉ := increasing.monotone ho
  have h₁₀ : 2 * incrementAt x ≤ P := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hg
  have h₁₁ := Nat.mul_le_mul_right (mult i x) h₁₀
  rw [mul_assoc, mul_comm (incrementAt x)] at h₁₁
  have h₁₂ := Nat.le_mul_of_pos_left (incrementAt x) (hi.trans_le (mult_lower h₀ i))
  unfold incrementAt at h₁₁ h₁₂
  rw [Nat.mul_sub] at h₁₁ h₁₂
  omega

end A211384Global
#print axioms A211384Global.LightPair.column_bound
