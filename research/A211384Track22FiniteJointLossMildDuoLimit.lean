import A211384Track22FiniteJointLossMildDuoSplit

/-!
# A pair of large deletions must be close and bounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_duo_limit (h : Prior n) (hn : z≤n)
    (ht : 6*x<q*(z/5)) (hq : q≤43) (hx : 0<x)
    (hu : p*(3*x/p)=3*x) (hv : r*(3*x/r)=3*x) (hl : p<r)
    (hc : jointMargin z<Q 2 (3*x/p)*Q 2 (3*x/r)) :
    p≤62 := by
  by_contra! hp
  have hi := Nat.mul_le_mul_right (z/5) hq
  have hh := Nat.mul_le_mul_right (3*x/p) hp
  rw [hu] at hh
  have ha := Nat.mul_lt_mul_of_pos_right hl (show 0<3*x/r from
    Nat.pos_of_mul_pos_left (by rw [hv];omega))
  rw [hv] at ha
  have ha := lt_of_lt_of_eq ha hu.symm
  have hb := Nat.lt_of_mul_lt_mul_left ha
  have hh' : 0<3*x/r := Nat.pos_of_mul_pos_left (by rw [hv];omega : 0<r*(3*x/r))
  have hj : 17*(6*(3*x/p))≤7*z := by clear * - hi hh ht;omega
  have hk : 1<3*x/p := by omega
  have hg := h.origin_join (by decide : 0<2) hk (by decide : 0<3) (.inr (by decide))
    (by omega : 2*(3*x/r)≤3*(3*x/p)) (le_refl _) (by clear * - hn hj hk;omega)
  have hu' := Nat.le_mul_of_pos_right (Q 2 (3*x/r)) (positive hh')
  rw [quot] at hu'
  exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ hu')
    (le_trans hg (term_mono (by clear * - hj;omega : 2*(3*(3*x/p))≤7*z/17)))) hc

theorem joint_duo_close (hx : 0<x)
    (hu : p*(3*x/p)=3*x) (hv : r*(3*x/r)=3*x)
    (h₁ : 17*(2*(3*x/p))≤7*z)
    (hc : jointMargin z<Q 2 (3*x/p)*Q 2 (3*x/r)) :
    r<2*p := by
  by_contra! hh
  have hi := Nat.mul_le_mul_right (3*x/r) hh
  rw [hv,Nat.mul_comm 2 p,Nat.mul_assoc] at hi
  have hi := le_trans hi (le_of_eq hu.symm)
  have hp := Nat.pos_of_mul_pos_right (by rw [hu];omega : 0<p*(3*x/p))
  have hh' : 0<3*x/r := Nat.pos_of_mul_pos_left (by rw [hv];omega : 0<r*(3*x/r))
  have hk := Nat.le_of_mul_le_mul_left hi hp
  exact Nat.not_lt_of_ge (joint_duo_split (by omega) hh' h₁ hk) hc

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_duo_limit
#print axioms A211384Rounding.joint_duo_close
