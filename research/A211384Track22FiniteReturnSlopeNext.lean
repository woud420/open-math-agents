import A211384Track22FiniteReturnSlopeRise

/-!
# The exact condition for a rise uses only the intervening term and the next pitch
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnStep (i : Nat) :=
  if Q 2 i*(a (i+1)-a i) ≤ a (2*i+1)-a (2*i) then
    K 2 (i+1) - Q 2 i % K 2 (i+1)
  else returnRound i

theorem return_step_ge (i : Nat) : returnRound i≤returnStep i := by
  unfold returnStep
  split
  · exact Nat.mod_le ..
  exact Nat.le_refl _

theorem return_step_monotone (hk : 0<k) (hh : k∣y) (hi : x<y) :
    x+(k-x%k)≤y := by
  have h₁ := Nat.div_add_mod x k
  have h₂ := Nat.mod_lt x hk
  have h₄ := ((after_spec (u:=x) hk).2.2 _ hh).mp hi
  rw [afterGrid,roundTo,Nat.mul_comm (x/k)] at h₄
  omega

theorem return_step_cost (hi : 2≤ i) (hh : Q 2 i≤Q 2 (i+1)) :
    Q 2 i+returnStep i≤Q 2 (i+1) := by
  have h₁ := gap (by omega : 2*i≤2*i+1)
  have h₂ := gap (by omega : i≤ i+1)
  have h₃ := gap (by omega : 2*i+1≤2*(i+1))
  unfold returnStep
  split
  · rename_i ht
    rw [Nat.mul_sub,quot] at ht
    have h₄ : Q 2 i<Q 2 (i+1) := by
      apply Nat.lt_of_mul_lt_mul_right (a:=a (i+1))
      rw [quot]
      omega
    apply return_step_monotone (pitch_pos (by decide) (by omega)) _ h₄
    rw [quotient_formula (by decide : 1<2) (by omega : 3≤ i+1)]
    exact Nat.dvd_mul_left ..
  exact return_round_cost hi hh

theorem return_step_zero (hi : 2≤ i) (hh : Q 2 i≤Q 2 (i+1)) :
    returnStep i=0 ↔ Q 2 i=Q 2 (i+1) := by
  constructor
  · intro hx
    have hd := return_round_zero.mp (Nat.eq_zero_of_le_zero
      (Nat.le_trans (return_step_ge i) (Nat.le_of_eq hx)))
    apply Nat.le_antisymm hh
    apply Nat.le_of_not_gt
    intro hr
    rw [returnStep,if_pos (return_slope_rise hi hr hd).1] at hx
    have := Nat.mod_lt (Q 2 i) (pitch_pos (by decide : 1<2) (by omega : 0< i+1))
    omega
  intro hx
  have := return_step_cost hi hh
  omega

end A211384Rounding
#print axioms A211384Rounding.return_step_ge
#print axioms A211384Rounding.return_step_monotone
#print axioms A211384Rounding.return_step_cost
#print axioms A211384Rounding.return_step_zero
