import A211384Track22FiniteJointLossOrbitFullTwins

/-!
# The four comparisons when eleven or thirteen is third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_full_top_five (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : r∣x) (hw : w∣x) (ho : ¬2∣r) (hi : 5*r≤2*w) :
    a (2*x)*(jointFiveQ x w*a (jointFiveAt x w))≤a (5*x-1)*a (jointFiveAt x r) := by
  obtain ⟨hy,he⟩ := joint_full_at hx hr
  have hp := Nat.pos_of_dvd_of_pos hr hx
  have hv := h.product hp (by decide : 0<2) hy (.inl ho)
    (by rw [Nat.mul_left_comm,he];omega)
  rw [he,Nat.mul_left_comm,he] at hv
  unfold jointFiveQ
  rw [quot]
  exact le_trans (Nat.mul_le_mul_left _ (term_mono (joint_full_at_le hx hw hr hi)))
    (le_trans hv (Nat.mul_le_mul_right _ (term_mono (by omega))))

theorem Prior.joint_full_middle_five (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : r∣x) (hs : s∣x) (hv : v∣x) (hi : 7≤r) (hj : 11≤s)
    (hk : 5*s≤3*v) :
    jointFiveQ x r*a (jointFiveAt x r)*(jointFiveQ x v*a (jointFiveAt x v))≤
      a (5*x-1)*a (jointFiveAt x s) := by
  let k := (5*s+6)/7
  exact h.joint_full_twins hx hn hr hv hs (by unfold k;omega : 0<k)
    (by decide : 0<3) (.inr (by decide)) (le_trans (by unfold k;omega : 5*s≤k*7)
      (Nat.mul_le_mul_left _ hi)) hk (by unfold k;omega)

theorem Prior.joint_full_bottom_five (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hs : s∣x) (hu : u∣x) (hi : 11≤s) (hj : 11≤u) (ho : ¬2∣u) :
    jointFiveQ x s*a (jointFiveAt x s)*jointFiveQ x u≤a (5*x-1) := by
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.zero_lt_of_lt (joint_full_at hx hu).1))
  rw [Nat.mul_assoc (_*_)]
  exact h.joint_full_twins hx hn hs hu hu (by omega : 0<u/2)
    (by decide : 0<5) (.inr (by decide)) (le_trans (by omega : 5*u≤u/2*11)
      (Nat.mul_le_mul_left _ hi)) le_rfl (by omega)

theorem Prior.joint_full_square_five (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (ht : t∣x) (hi : 11≤t) :
    jointFiveQ x t^2≤a (5*x-1) := by
  have hv := h.joint_full_twins hx hn ht ht ht (by decide : 0<5) (by decide : 0<5)
    (.inl (by decide)) le_rfl le_rfl (by omega)
  have hp := positive (Nat.zero_lt_of_lt (joint_full_at hx ht).1)
  rw [←Nat.pow_two,Nat.mul_pow,Nat.pow_two (a _)] at hv
  apply Nat.le_of_mul_le_mul_right _ hp
  exact le_trans (Nat.le_mul_of_pos_right _ hp)
    (by rw [Nat.mul_assoc];exact hv)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_full_top_five
#print axioms A211384Rounding.Prior.joint_full_middle_five
#print axioms A211384Rounding.Prior.joint_full_bottom_five
#print axioms A211384Rounding.Prior.joint_full_square_five
