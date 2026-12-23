import A211384Track22RecoverScaleStep

/-!
# A forced fall at arbitrary scale under the two endpoint budget
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.scale_fall (h : BestTie n z x y)
    (hl : 2*z < x) (hy : p*s ≤ y) (hi : y ≤ p*(s+1))
    (ht : (x-1)*(p*(s+1)) < (n+1)*z)
    (hb : b < z) (ha : 4*a b ≤ a s)
    (he : z < p*b) (hr : 3*b ≤ s) (hg : (p*s)^2 < (n+1)*(p*b))
    (hc : Q p b*(a x-a (x-1))+(a y-a (p*s)) ≤ Q p s) :
    Q p (s+1) < Q p s := by
  have hz := h.after_two
  have hu := Nat.mul_le_mul_left p hr
  rw [Nat.mul_left_comm] at hu
  have hh := h.larger he (by omega : 2*(p*b) ≤ p*s) hu (by rwa [←sq])
  have hv := Nat.mul_lt_mul_of_pos_right hh (positive (by omega : 0 < z))
  rw [Nat.mul_right_comm (a n),←sq] at hv
  have ht' := hv.trans_le (Nat.mul_le_mul_right _ h.contact)
  by_contra! hd
  have hx := strict_index (show x-1 < x by omega)
  have hi' := term_mono hy
  have hw := step_gap hy (h.step_wide hl hi ht) hd
  have hw' : (Q p s-(a y-a (p*s)))*a (x-1) ≤
      (a x-a (x-1))*(Q p s*a s+(a y-a (p*s))) := by
    rwa [quot,Nat.add_sub_of_le hi']
  have h₁ := scale_charge ha (strict_index hb)
    (show 0 < a x-a (x-1) by omega) hc hw'
  rw [Nat.add_sub_of_le hx.le,quot,quot,Nat.add_sub_of_le hi'] at h₁
  exact ht'.not_ge h₁

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.scale_fall
