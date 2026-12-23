import A211384Track22RecoverRimMod

/-!
# Transport of the forced last digit to the half index
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.close_half_length (h : FirstTilt n z (2*z+1) (3*z+1)) (hc : CloseSteps z)
    (ht : 2*t=3*z) : nextJump z < Q 2 t := by
  have hz := h.base
  have hd := Nat.mul_lt_mul_of_pos_right (h.close_digit hc).1
    (positive (show 0 < z by omega))
  rw [Nat.mul_right_comm,quot,quot,Nat.mul_comm (a (2*z)),←ht,←quot 2 t] at hd
  have he := Nat.mul_le_mul_left (nextJump z) (term_mono (by omega : t ≤ 2*z))
  exact Nat.lt_of_mul_lt_mul_right (he.trans_lt hd)

theorem close_half_exact (ht : 2*t=3*z) (hc : CloseSteps z) :
    Q 2 (t+1)*a (t+1) = Q 2 t*a t + (nextJump z+1) := by
  rw [quot,quot,Nat.mul_add,ht,Nat.mul_one,nextJump]
  have := PowerLoss.strict_index (show 3*z+1 < 3*z+2 by omega)
  have := hc.2
  omega

theorem FirstTilt.close_half (h : FirstTilt n z (2*z+1) (3*z+1))
    (hc : CloseSteps z) (ht : 2*t=3*z) :
    Q 2 (t+1) ≤ Q 2 t ∧
    (Q 2 t ≤ Q 2 (t+1) →
      a (t+1) = a t+1 ∧ Q 2 t = nextJump z+1) := by
  have hh := close_half_exact ht hc
  have hv := h.close_half_length hc ht
  have hi := increases t
  have hz := h.base
  have ha := positive (by omega : 0 < t)
  have ho := Nat.mul_le_mul_left (Q 2 t) (by omega : a t+1 ≤ a (t+1))
  rw [Nat.mul_add,Nat.mul_one] at ho
  have hl := Nat.le_of_mul_le_mul_right
    (show Q 2 (t+1)*a (t+1) ≤ Q 2 t*a (t+1) by omega) (by omega : 0 < a (t+1))
  refine ⟨hl,fun hm => ?_⟩
  rw [le_antisymm hl hm] at hh
  have hj := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_add,Nat.mul_one,hh];omega : Q 2 t*a (t+1) ≤ Q 2 t*(a t+1)) (by omega)
  exact ⟨by omega,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.close_half_length
#print axioms A211384Rounding.LastFall.close_half_exact
#print axioms A211384Rounding.LastFall.FirstTilt.close_half
