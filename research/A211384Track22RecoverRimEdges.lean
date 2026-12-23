import A211384Track22RecoverRimUnit

/-!
# The exact two interior terms and the last bounded doubling quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.close_edges (h : FirstTilt n z (2*z+1) (3*z+1)) (hc : CloseSteps z) :
    a (6*z) = Q 2 z*Q 3 z*a z ∧
    a (6*z+2) = a (6*z)+Q 2 z ∧
    a (6*z+3) = a (6*z)+Q 3 z := by
  have hz := h.base
  have hp := positive (by omega : 0 < z)
  have hu : a (2*z+1)-a (2*z) ≤ a z := by rw [hc.1]; omega
  have hv : a (3*z+1)-a (3*z) ≤ a z := by rw [hc.2]; omega
  have ht := (h.corner (by omega) (by omega) hu hv).2.2
  refine ⟨ht,?_,?_⟩
  · rw [show 6*z+2=2*(3*z+1) by omega,←quot 2 (3*z+1),h.flat_two (by omega) hu,
      hc.2,Nat.mul_add,Nat.mul_one,ht,Nat.mul_assoc,quot]
  rw [show 6*z+3=3*(2*z+1) by omega,←quot 3 (2*z+1),h.flat_three (by omega) hv,
    hc.1,Nat.mul_add,Nat.mul_one,ht,Nat.mul_comm (Q 2 z),Nat.mul_assoc,quot]

theorem FirstTilt.close_four (h : FirstTilt n z (2*z+1) (3*z+1)) (hc : CloseSteps z) :
    Q 2 (3*z+2) = Q 2 z := by
  have hn := h.plus_five
  have hz := h.base
  have hh := h.close_total hc
  have he : Q 2 z < Q 3 z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a z)
    rw [quot,quot]
    exact PowerLoss.strict_index (by omega)
  have hl := Nat.mul_le_mul_left (Q 3 z) (show 2 ≤ a z from by have := above hz;omega)
  rw [quot,Nat.mul_two] at hl
  rw [Nat.mul_assoc,quot] at hh
  exact below_one (h.binary_pre hz (by omega : 3*z ≤ 3*z+2) (by omega))
    (by omega) (show a n < Q 2 z*a (3*z)+a (3*z) by omega) (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.close_edges
#print axioms A211384Rounding.LastFall.FirstTilt.close_four
