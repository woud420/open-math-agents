import A211384SplitOdd

/-!
# Small multipliers when the half-index term misses the predecessor

Put E=F+1, Y=tEF, X=Y+1 and V=XH+1. The rounding quotient u
at p+1 satisfies 3(u−1)=tF and u∣V. Thus u divides the signed
quantity (9−2t)H+t. When 33H≤F this forces exact equality.
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

variable {F t X u H : ℕ}

theorem small_carry (ht : 0<t) (hh : 0<H) (hF : 33*H≤F)
    (hx : X=t*(F+1)*F+1) (hu : 3*(u-1)=t*F) (hd : u∣X*H+1) :
    t=5 ∧ H=5 ∨ t=6 ∧ H=2 ∨ t=9 ∧ H=1 := by
  have htF : 0<t*F := Nat.mul_pos ht (by omega)
  have hu₀ : 1<u := by omega
  have hu' : 3*u=t*F+3 := by omega
  have h₀ : t*(X*H+1)+u*(9*H)+2*(t*H)=u*(3*(t*F+t)*H)+(9*H+t) := by
    rw [hx]
    linear_combination (3*H)*hu' - ((t*F+t)*H)*hu'
  have h₁ : 2*(t*H) ≡ 9*H+t [MOD u] := by
    have h₂ := (Nat.dvd_add (dvd_mul_of_dvd_right hd t) (dvd_mul_right u (9*H))).modEq_zero_nat.add_right (2*(t*H))
    have h₃ := (dvd_mul_right u (3*(t*F+t)*H)).modEq_zero_nat.add_right (9*H+t)
    rw [h₀,zero_add] at h₂
    rw [zero_add] at h₃
    exact h₂.symm.trans h₃
  have h₄ : 33*(t*H)≤t*F := by rw [mul_left_comm];exact Nat.mul_le_mul_left t hF
  have h₅ := Nat.le_mul_of_pos_left H ht
  have h₆ := Nat.le_mul_of_pos_right t hh
  have h₇ := h₁.eq_of_lt_of_lt (by omega) (by omega)
  have h₈ : t≤9 := Nat.le_of_mul_le_mul_right (show t*H≤9*H by omega) hh
  interval_cases t <;> omega

#print axioms small_carry
end A211384Split
