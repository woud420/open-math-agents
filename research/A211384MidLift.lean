import A211384MidRows

/-!
# Comparing each recovery with the doubling quotient of its complement
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p m : ℕ}

private theorem compare_row (hp : p.Prime) (hd : 8≤p*m) (hv : mult 2 (p*m)=2)
    (hw : 2 < mult 2 (p*m-1)) (i : ℕ) :
    mult p (2*m) * mult 2 m ≤ 4*lowerTerms p m i := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  have ha := (drop_two hd hv hw).2.1
  have hb := lower_exact hp hd hv hw i
  apply Nat.le_of_mul_le_mul_right _ (pos m hm)
  rw [mul_assoc,←mult_eq,←mult_eq,mul_left_comm p 2,mult_eq 2 (p*m),hv,
    mul_assoc 4,mul_comm _ (a m),←hb]
  omega

theorem lift_row (hp : p.Prime) (hd : 8≤p*m) (hv : mult 2 (p*m)=2)
    (hw : 2 < mult 2 (p*m-1)) (he : ¬Earlier (2*(p*m))) (i : ℕ) :
    p^83*(mult 2 m)^37 ≤ 2^83*(4*lowerTerms p m i)^37 := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  have ht := low_double (by omega) hv
  have h₀ := Nat.mul_pos (by decide : 0<2) hm
  have h₁ := Nat.le_mul_of_pos_left (2*m) hp.pos
  have hr := compare_row hp hd hv hw i
  rw [mul_left_comm] at he
  have ht' := Nat.mul_le_mul_left 2 ht.le
  rw [mul_left_comm] at ht'
  have hx := all_transfer h₀ h₁ (by omega) le_rfl he
  rw [mult_eq p (2*m),mul_pow (mult p (2*m)),mul_pow p,mul_pow 2 (2*m)] at hx
  have hy : p^83 ≤ 2^83*(mult p (2*m))^37 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos h₀ 83) (pow_pos (pos _ h₀) 37))
    rw [mul_assoc (p^83),mul_assoc (2^83),mul_left_comm ((2*m)^83),←mul_assoc (2^83)] at hx
    exact hx
  refine (Nat.mul_le_mul_right _ hy).trans ?_
  rw [mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)

/-- The lower bound grows with the complementary doubling quotient. -/
theorem lift_small (hp : p=5 ∨ p=11) (hd : 8≤p*m)
    (hv : mult 2 (p*m)=2) (hw : 2 < mult 2 (p*m-1)) (he : ¬Earlier (2*(p*m))) (i : ℕ) :
    (if p=5 then 9 else 54)*mult 2 m < lowerTerms p m i := by
  have hp' : p.Prime := by rcases hp with rfl|rfl <;> decide
  have h₀ := low_double (by omega) hv
  have hm : 600≤2*m := by rcases hp with rfl|rfl <;> omega
  have hr := compare_row hp' hd hv hw i
  have hx := mult_lower (by omega : 0 < m) 2
  have hz : 0 < mult 2 m := by omega
  rw [mul_left_comm] at he
  rcases hp with rfl|rfl
  · have h₁ := fifth (m:=2*m) (by omega) (by omega) le_rfl he
    rw [mult_eq 5 (2*m)] at h₁
    have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_right h₁) hz
    simp only [if_true]
    omega
  · have h₁ := eleven (m:=2*m) (by omega) (by omega) le_rfl he
    rw [mult_eq 11 (2*m)] at h₁
    have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_right h₁) hz
    simp only [if_neg (by decide : (11:ℕ)≠5)]
    omega

end A211384Short.Mid
#print axioms A211384Short.Mid.lift_row
#print axioms A211384Short.Mid.lift_small
