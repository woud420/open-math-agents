import A211384Track22FiniteJointLossMild5

/-!
# Lifting the first numerator of the five deletion family
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointMild5Total (p q x r u v : Nat) :=
  a (q*x)*a (5*p*(x/u))*a (5*p*(x/v))≤a (p*x-1)^2*a (q*(x/r))

theorem Prior.joint_mild_bridge (h : Prior n) (hx : 0<x) (hn : p*x≤n) (hr : r∣x)
    (h₃ : 1<q*(x/r)) (ha : ¬2∣r) (hl : 5<r)
    (hm : 0<m) (hh : m*q<p)
    (hb : a (5*p*(x/u))*a (5*p*(x/v))≤a (p*x-1)*a (m*(q*(x/r)))) :
    JointMild5Total p q x r u v := by
  have hi := Nat.mul_div_cancel' hr
  have h₁ := Nat.mul_lt_mul_of_pos_right hh hx
  rw [Nat.mul_assoc] at h₁
  have h₄ := h.product (by omega : 0<r) hm h₃ (.inl ha)
    (by rw [Nat.mul_left_comm r m,Nat.mul_left_comm r q,hi];omega)
  rw [Nat.mul_left_comm r q,hi,Nat.mul_left_comm r m,Nat.mul_left_comm r q,hi] at h₄
  have h₅ := le_trans h₄ (Nat.mul_le_mul_right _ (term_mono (by omega : m*(q*x)≤p*x-1)))
  unfold JointMild5Total
  rw [Nat.pow_two]
  rw [Nat.mul_assoc (a (q*x))]
  apply le_trans (Nat.mul_le_mul_left (a (q*x)) hb)
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul_left (a (p*x-1)) h₅)
    (le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_mild_bridge
