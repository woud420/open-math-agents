import A211384Track22RecoverNarrowBill

/-!
# A decrease on a fixed earlier scale for either slow interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def Shrink (u v x : ℕ) : Prop :=
  a (v*x/u)*a u < a v*a x

theorem shrink_at (hc : c*a u ≤ a v) (hh : a y < c*a x)
    (hu : 0 < u) (ht : v*x < (y+1)*u) : Shrink u v x := by
  have hl := (Nat.div_lt_iff_lt_mul hu).mpr ht
  unfold Shrink
  apply (Nat.mul_le_mul_right _ (term_mono (by omega : v*x/u ≤ y))).trans_lt
  rw [Nat.mul_comm (a y)]
  have he := Nat.mul_lt_mul_of_pos_left hh (positive hu)
  rw [Nat.mul_left_comm] at he
  exact he.trans_le (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ hc)

theorem FirstTilt.two_intervals (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hq : q ≤ z) (hm : modulus y ≤ b*a q)
    (hc : c*a u ≤ a v) (hu : 0 < u) (hb : b ≤ c)
    (hl : v*q < (z+1)*u ∨ v*(2*z) < (y+1)*u) :
    Shrink u v q ∨ Shrink u v (2*z) := by
  obtain ⟨h₁,h₂,_⟩ := h.dual_low hy hq hm
  have hd := (h.loss_cost hy).1
  rcases hl with hl|hl
  · have hv := (Nat.le_mul_of_pos_left _ hd).trans_lt h₁
    exact .inl (shrink_at hc (hv.trans_le (Nat.mul_le_mul_right _ hb)) hu hl)
  have hv := (Nat.le_mul_of_pos_left _ hd).trans_lt h₂
  exact .inr (shrink_at hc (hv.trans_le (Nat.mul_le_mul_right _ hb)) hu hl)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.shrink_at
#print axioms A211384Rounding.LastFall.FirstTilt.two_intervals
