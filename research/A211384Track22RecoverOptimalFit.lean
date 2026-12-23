import A211384Track22RecoverOptimalPath

/-!
# Fitting a split comparison at one sixth of the upper endpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.prime_position (h : BestTie n z x y) (hx : 3*z+4 ≤ x)
    (hy : x+2 ≤ y) (hs : 2*s=y-1) :
    y < 4*z ∧ s+3 ≤ x ∧ 2 < s/3 ∧ s/3 < z ∧ z < 2*(s/3) ∧ 3*(s/3) ≤ s := by
  have h₁ := h.left
  have h₂ := h.right
  have hz := h.after_two
  have sw : FirstTie n z y x := by
    refine ⟨⟨h.base,by omega,by omega,?_,?_⟩,h.late,h.before,h.last⟩
    · rw [Nat.mul_comm];exact h.fit
    rw [Nat.mul_comm (a y)];exact h.contact
  have := sw.box
  omega

theorem BestTie.prime_fit (h : BestTie n z x y) (hx : 3*z+4 ≤ x)
    (hy : x+2 ≤ y) (hs : 2*s=y-1) :
    (y-1)^2 < (n+1)*(2*(s/3)) := by
  obtain ⟨hu,_,_,_,h₀,_⟩ := h.prime_position hx hy hs
  have hz := h.after_two
  have hm : (y-1)*z ≤ x*(2*(s/3)) := by
    have hl := Nat.mul_le_mul_right (2*(s/3)) hx
    have hh := Nat.mul_le_mul_right z (show y-1 ≤ 6*(s/3)+4 by omega)
    nlinarith only [hl,hh,h₀]
  have he := Nat.mul_le_mul_right (y-1) hm
  have hv := Nat.mul_le_mul_right (2*(s/3)) (Nat.mul_le_mul_left x (Nat.sub_le y 1))
  have hh := Nat.mul_lt_mul_of_pos_right h.fit (by omega : 0 < 2*(s/3))
  rw [Nat.mul_right_comm (y-1),Nat.mul_right_comm x] at he
  rw [Nat.mul_right_comm (n+1)] at hh
  rw [sq]
  exact Nat.lt_of_mul_lt_mul_right ((he.trans hv).trans_lt hh)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.prime_position
#print axioms A211384Rounding.LastFall.BestTie.prime_fit
