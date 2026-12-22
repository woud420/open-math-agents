import A211384Track22ActualThree

/-!
# The upper and lower pairs of even indices at an odd base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def stepTwo (b : ℕ) := a (2*b)-a (2*(b-1))

theorem FirstTilt.upper_width (h : FirstTilt n z (3*z) (3*z))
    (hb : 2*b+1=3*z) :
    stepTwo (3*b+1) + (a n-a (n-1)) = a n-a (n-3) ∧
    stepTwo (3*b+1) < (K 3 z-(Q 3 z-Q 3 (3*z)))*a (3*z) := by
  have hn := h.square_three.1
  have hz := h.base
  have hs := h.range_three
  have hl := gap (by omega : n-1 ≤ n)
  have ht := term_mono (by omega : n-3 ≤ n-1)
  unfold stepTwo
  rw [show 2*(3*b+1)=n-1 by omega,show 2*(3*b+1-1)=n-3 by omega]
  omega

theorem FirstTilt.together (h : FirstTilt n z (3*z) (3*z))
    (hb : 2*b+1=3*z) :
    stepTwo (3*b+1) + (Q 3 z-Q 3 (3*z))*a (3*z) <
      Q 3 z * stepTwo (b+1) := by
  have hz := h.base
  have hn := h.square_three.1
  have ht := h.width_three
  have hw := (h.upper_width hb).1
  have hp := gap (by omega : n-1≤n)
  have hc : a (3*z)-a (3*z-1) ≤ stepTwo (b+1) := by
    unfold stepTwo
    rw [show 2*(b+1)=3*z+1 by omega,show 2*(b+1-1)=3*z-1 by omega]
    exact Nat.sub_le_sub_right (increases (3*z)).le _
  have := ht.trans (Nat.mul_le_mul_left _ hc)
  omega

theorem FirstTilt.flat_pair (h : FirstTilt n z (3*z) (3*z)) (hb : 2*b+1=3*z)
    (hl : Q 2 b=Q 2 (b+1)) (hu : Q 2 (3*b)=Q 2 (3*b+1)) :
    a (3*b+1)-a (3*b) < Q 3 b*(a (b+1)-a b) := by
  have hz := h.base
  have hh := h.together hb
  unfold stepTwo at hh
  rw [flat_width (by rw [Nat.add_sub_cancel]; exact hu : Q 2 (3*b+1-1)=Q 2 (3*b+1)),
    flat_width (by rw [Nat.add_sub_cancel]; exact hl : Q 2 (b+1-1)=Q 2 (b+1)),
    Nat.add_sub_cancel,Nat.add_sub_cancel,←hu,←hl] at hh
  have hi := Nat.lt_of_add_right_lt hh
  have ht := Nat.mul_le_mul_right (Q 2 b) (h.square_three.2.2.1)
  rw [show 3*z-1=2*b by omega,←switch_products 2 3 b (by omega)] at ht
  rw [←Nat.mul_assoc] at hi
  have hv := hi.trans_le (Nat.mul_le_mul_right _ ht)
  rw [Nat.mul_assoc] at hv
  exact Nat.lt_of_mul_lt_mul_left hv

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.upper_width
#print axioms A211384Rounding.LastFall.FirstTilt.together
#print axioms A211384Rounding.LastFall.FirstTilt.flat_pair
