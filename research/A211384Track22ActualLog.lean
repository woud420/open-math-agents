import A211384Track22ActualWhole

/-!
# Greedy costs at a first failed comparison
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.previous (h : FirstTilt n z x y) (hb : 1 < b)
    (hu : 2*b ≤ u) (hv : 3*b ≤ v) (hi : i < n) (ht : u*v < (i+1)*b) :
    a u * a v ≤ a i * a b :=
  Nat.le_of_not_lt fun hh => h.before _ _ _ _ hi ⟨hb,hu,hv,ht,hh⟩

theorem FirstTilt.lower_left (h : FirstTilt n z x y) (hx : 2*z < x) :
    a (x-1) * a y ≤ a (n-3) * a z := by
  have hz := h.base
  have hy := h.right
  have hn := h.floor
  refine h.previous hz (by omega) hy (by omega) ?_
  have ht := h.fit
  rw [Nat.add_mul,Nat.one_mul] at ht
  rw [Nat.sub_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul,Nat.sub_mul]
  have := Nat.mul_le_mul_right z (by omega : 3 ≤ n)
  omega

theorem FirstTilt.lower_right (h : FirstTilt n z x y) (hy : 3*z < y) :
    a x * a (y-1) ≤ a (n-2) * a z := by
  have hz := h.base
  have hx := h.left
  have hn := h.floor
  refine h.previous hz hx (by omega) (by omega) ?_
  have ht := h.fit
  rw [Nat.add_mul,Nat.one_mul] at ht
  rw [Nat.mul_sub,Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.sub_mul]
  have := Nat.mul_le_mul_right z (by omega : 2 ≤ n)
  omega

theorem balance_cost (hi : i ≤ n) (hl : a u*a y ≤ a i*a z) (hu : a n*a z < a x*a y) :
    (a n-a i)*a z < (a x-a u)*a y := by
  have := Nat.mul_le_mul_right (a z) (term_mono hi)
  rw [Nat.sub_mul,Nat.sub_mul]
  omega

theorem FirstTilt.left_cost (h : FirstTilt n z x y) (hx : 2*z < x) :
    (a n-a (n-3))*a z < (a x-a (x-1))*a y ∧
      (a n-a (n-3))*a z < modulus x*a y := by
  have hh := balance_cost (Nat.sub_le ..) (h.lower_left hx) h.loss
  have hz := h.base
  have := step_le (by omega : 3 ≤ x)
  exact ⟨hh,hh.trans_le (Nat.mul_le_mul_right _ (by omega))⟩

theorem FirstTilt.right_cost (h : FirstTilt n z x y) (hy : 3*z < y) :
    (a n-a (n-2))*a z < (a y-a (y-1))*a x ∧
      (a n-a (n-2))*a z < modulus y*a x := by
  have hl := h.lower_right hy
  have hu := h.loss
  rw [Nat.mul_comm (a x)] at hl hu
  have hh := balance_cost (Nat.sub_le ..) hl hu
  have hz := h.base
  have := step_le (by omega : 3 ≤ y)
  exact ⟨hh,hh.trans_le (Nat.mul_le_mul_right _ (by omega))⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.previous
#print axioms A211384Rounding.LastFall.FirstTilt.lower_left
#print axioms A211384Rounding.LastFall.FirstTilt.lower_right
#print axioms A211384Rounding.LastFall.FirstTilt.left_cost
#print axioms A211384Rounding.LastFall.FirstTilt.right_cost
