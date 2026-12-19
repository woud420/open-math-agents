import A211384Track22FiniteEndSmallFour
import A211384Track22GridLaneCost
import A211384Track22FiniteGridUniform

/-!
# An explicit quartic lower bound before a first decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.lane_cube (h : Prior n) (hy : 648≤y) (hn : y<n) :
    (y/648)*(y*y*y)≤a y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hh : y<1296
    · rw [show y/648=1 by omega,Nat.one_mul]
      exact h.small_cube (by omega) hn
    have hi := ih (y/2) (by omega) (by omega) (by omega)
    have hf := Nat.mul_le_mul (h.pack_thirtySeven (by omega : 96≤y/2) (by omega)) hi
    rw [quot] at hf
    have hv : 4*y≤9*(y/2) := by omega
    have hz := Nat.mul_le_mul (by omega : y/648≤3*(y/2/648))
      (Nat.mul_le_mul (Nat.mul_le_mul hv hv) hv)
    have he : 64*(y/648*(y*y*y)) ≤ 2187*(y/2/648*(y/2*(y/2)*(y/2))) := by
      rw [show 64=4*4*4 by decide,show 2187=3*9*9*9 by decide]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hz (Nat.le_of_eq (by ac_rfl)))
    have := term_mono (by omega : 2*(y/2)≤y)
    omega

theorem Prior.lane_pay (h : Prior n) (he : d≤y*y*y)
    (ht : (648*(b+1))^3≤d) (hn : y<n) : b*d≤a y := by
  have hy : 648*(b+1)≤y := by
    apply Nat.le_of_not_lt
    intro hl
    have hh := Nat.pow_lt_pow_left hl (by decide : 3≠0)
    rw [Nat.pow_succ,Nat.pow_two] at hh
    omega
  exact Nat.le_trans (Nat.mul_le_mul (by omega : b≤y/648) he) (h.lane_cube (by omega) hn)

end A211384Rounding
#print axioms A211384Rounding.Prior.lane_cube
#print axioms A211384Rounding.Prior.lane_pay
