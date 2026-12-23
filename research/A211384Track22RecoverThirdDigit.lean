import A211384Track22RecoverThirdBand

/-!
# A short list of rational ratios when the tripling quotient has not dropped
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem near_digit {f : ℕ} (hb : b+3 ≤ u) (hc : b < c)
    (hf : f+3=2*u) (hi : f < t) (hs : t ≤ 2*u+4)
    (he : c*f=t*b) :
    1 ≤ c-b ∧ 2*(c-b) < t-f ∧ t-f ≤ 7 ∧ 7*b < 6*u ∧
      (c-b)*f=(t-f)*b := by
  have h₁ : (c-b)*f=(t-f)*b := by
    rw [Nat.sub_mul,Nat.sub_mul,he,Nat.mul_comm b]
  have h₂ := Nat.mul_lt_mul_of_pos_left (show 2*b < f by omega)
    (by omega : 0 < c-b)
  rw [h₁,←Nat.mul_assoc] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₂
  have h₄ : 7*(c-b) ≤ 3*(t-f) := by omega
  have h₅ := Nat.mul_le_mul_right f h₄
  rw [Nat.mul_assoc,Nat.mul_assoc,h₁] at h₅
  have h₆ : 7*b ≤ 3*f := Nat.le_of_mul_le_mul_left (by
    rw [Nat.mul_left_comm,Nat.mul_left_comm (t-f) 3];exact h₅) (by omega : 0 < t-f)
  exact ⟨by omega,by omega,by omega,by omega,h₁⟩

theorem third_choices {f : ℕ} (hf : f%2=1) (hc : 1 ≤ c)
    (ht : 2*c < t) (hs : t ≤ 7) (he : c*f=t*b) :
    (3*b=f ∨ 5*b=f ∨ 5*b=2*f ∨ 7*b=f ∨ 7*b=2*f ∨ 7*b=3*f) := by
  have hl : c=1 ∨ c=2 ∨ c=3 := by omega
  have hh : t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  rcases hl with rfl|rfl|rfl <;> rcases hh with rfl|rfl|rfl|rfl|rfl <;> omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.near_digit
#print axioms A211384Rounding.LastFall.third_choices
