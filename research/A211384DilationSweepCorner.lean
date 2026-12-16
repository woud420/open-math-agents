import A211384DilationSweep

/-!
# An unaligned descent test from an iterated gcd bound
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y n t z b H : ℕ}

theorem sweep_corner (hu : Bad n) (hy : 26≤y) (hc : ¬y.Prime) (ho : y≤x)
    (ht : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b)
    (hcheck : a (y-1) ≤ sweep x (incrementAt y) (y-1)) :
    Bad y ∧ Earlier n := by
  apply sweep_descent hy hc ho hxy _ hcheck
  have h₃ := increasing.monotone (show t≤x-1 by omega)
  have h₄ := increasing.monotone (show z≤y-1 by omega)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (show incrementAt x≤a x-a t by unfold incrementAt;omega)
    (show incrementAt y≤a y-a z by unfold incrementAt;omega))).trans ?_
  by_contra! h₅
  rw [ha,←Nat.gcd_mul_lcm (a x) (a y),mul_comm _ H,←mul_assoc] at h₅
  have h₆ := Nat.lt_of_mul_lt_mul_right h₅
  have h₇ := corner_residue hu ht hz ha hb h₁ h₂
  have h₈ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₆) ((Nat.modEq_iff_dvd' h₆.le).mp h₇.symm)
  omega

end A211384Global
#print axioms A211384Global.sweep_corner
