import A211384Track22FiniteEndSmallFour

/-!
# Paying for the first of three odd deletions at an even modulus
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 180000000 in
theorem small_square_table (d : Nat) (hi : 58≤d) (hh : d<324) : d*d≤a d := by
  have hc : (List.range 324).all (fun j=>decide
      (58≤j → j*j≤psget (pscompute 2866) j))=true := by
    decide +kernel
  have he := of_decide_eq_true (List.all_eq_true.mp hc d (List.mem_range.mpr hh))
  rw [pscompute_get pack_certificate.1 (by omega : d<2869)] at he
  exact he hi

theorem Prior.small_square (h : Prior n) (hi : 58≤d) (hn : d<n) : d*d≤a d := by
  by_cases hh : d<324
  · exact small_square_table d hi hh
  exact Nat.le_trans (Nat.le_mul_of_pos_right (d*d) (by omega)) (h.small_cube (by omega) hn)

theorem Prior.small_start (h : Prior n) (hr : 3≤r) (hs : 3≤s)
    (hx : 0<x) (hl : t<s ∨ t<r) (hw : 2869≤2*(r*(s*(t*x)))) (hn : r*(s*x)<n) :
    2*(r*(s*(t*x)))≤a (r*(s*x)) := by
  have hh : 3*t≤r*(s*x) := by
    rcases hl with hh|hh
    · exact Nat.le_trans (Nat.mul_le_mul hr (Nat.le_of_lt hh))
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hx))
    have hh' : 3≤s := hs
    rw [Nat.mul_comm 3]
    exact Nat.mul_le_mul (Nat.le_of_lt hh) (Nat.le_trans hh' (Nat.le_mul_of_pos_right _ hx))
  have hz := Nat.mul_le_mul_right (r*(s*x)) hh
  have h₁ : 3*t*(r*(s*x))=3*(r*(s*(t*x))) := by ac_rfl
  rw [h₁] at hz
  have h₂ : 58≤r*(s*x) := by
    apply Nat.le_of_not_lt
    intro h₂
    have := Nat.mul_le_mul (by omega : r*(s*x)≤57) (by omega : r*(s*x)≤57)
    omega
  exact Nat.le_trans (by omega : 2*(r*(s*(t*x)))≤r*(s*x)*(r*(s*x)))
    (h.small_square h₂ hn)

end A211384Rounding
#print axioms A211384Rounding.small_square_table
#print axioms A211384Rounding.Prior.small_square
#print axioms A211384Rounding.Prior.small_start
