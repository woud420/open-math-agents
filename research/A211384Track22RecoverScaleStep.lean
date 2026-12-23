import A211384Track22RecoverScaleGap

/-!
# Paying the two endpoint increments with the difference between quotient levels
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.step_wide (h : BestTie n z x y)
    (hl : 2*z < x) (hi : p*(s+1) ≥ y)
    (ht : (x-1)*(p*(s+1)) < (n+1)*z) :
    (a (p*(s+1))-a y)*a (x-1) ≤ (a x-a (x-1))*a y := by
  have hr := h.right
  have ha := h.best (x-1) (p*(s+1)) (by omega) (by omega) ht
  rw [Nat.mul_comm,Nat.mul_comm (a x)] at ha
  rw [Nat.mul_comm (a x-a (x-1))]
  exact shift_jump hi (Nat.sub_le ..) ha

theorem step_gap (hy : p*s ≤ y)
    (hw : (a (p*(s+1))-a y)*a i ≤ (a x-a i)*a y)
    (hh : Q p s ≤ Q p (s+1)) :
    (Q p s-(a y-a (p*s)))*a i ≤ (a x-a i)*a y := by
  have hv := Nat.mul_le_mul_right (a (s+1)) hh
  rw [quot] at hv
  have hj := Nat.mul_le_mul_left (Q p s) (show a s+1 ≤ a (s+1) from increases s)
  rw [Nat.mul_add,Nat.mul_one,quot] at hj
  have hg := term_mono hy
  exact (Nat.mul_le_mul_right _ (by omega : Q p s-(a y-a (p*s)) ≤
    a (p*(s+1))-a y)).trans hw

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.step_wide
#print axioms A211384Rounding.LastFall.step_gap
