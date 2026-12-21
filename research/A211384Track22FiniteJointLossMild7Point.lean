import A211384Track22FiniteJointLossMild7Cover

/-!
# A projected pair can be charged using a short integer shift
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

abbrev JointMild7Index (x i : Nat) := i∣x ∧ 17≤x/i

def jointMild7Weight (x i : Nat) := jointMildQ 5 2 x i * jointMild7Q 5 7 x i

theorem joint_mild7_index_pos (h : JointMild7Index x i) (hb : 0<b) :
    17≤a (b*(x/i)) := by
  have hh := le_trans h.2 (Nat.le_mul_of_pos_left _ hb)
  exact le_trans (by decide : 17≤a 12) (term_mono (by omega))

theorem Prior.joint_mild7_shift (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hi : JointMild7Index x i) (hj : JointMild7Index x j)
    (ha : 0<b) (hb : 0<c) (hm : 0<m) (ht : m*b< i) (hl : 5*c*i≤m*b*j) :
    17*(jointMildQ 5 b x i*jointMildQ 5 c x j)≤a (5*x-1) := by
  have hi' := Nat.pos_of_dvd_of_pos hi.1 hx
  have hj' := Nat.pos_of_dvd_of_pos hj.1 hx
  have he₁ := Nat.mul_div_cancel' hi.1
  have he₂ := Nat.mul_div_cancel' hj.1
  have hk := le_trans hi.2 (Nat.le_mul_of_pos_left _ ha)
  have hh := Nat.mul_lt_mul_of_pos_right ht (by have := hi.2;omega : 0<x/i)
  rw [he₁,Nat.mul_assoc] at hh
  have hv : 5*(c*(x/j))≤m*(b*(x/i)) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hi' hj')
    calc
      _ = (5*c*i)*(j*(x/j)) := by ac_rfl
      _ ≤ (m*b*j)*(i*(x/i)) := by rw [he₁,he₂];exact Nat.mul_le_mul_right _ hl
      _ = _ := by ac_rfl
  have hs := h.origin_join (by decide : 0<5) (by omega : 1<b*(x/i)) hm
    (.inl (by decide)) hv (by omega : 5*(m*(b*(x/i)))≤5*x-1) (by omega)
  rw [Nat.mul_comm 17,Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (joint_mild7_index_pos hj hb)))
  unfold jointMildQ
  rw [quot]
  exact hs

theorem Prior.joint_mild7_single (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hi : JointMild7Index x i) (hl : 17≤ i) :
    17*jointMild7Weight x i≤a (5*x-1) := by
  unfold jointMild7Weight jointMild7Q
  rw [if_neg (by omega),Nat.mul_comm (jointMildQ _ _ _ _)]
  exact h.joint_mild7_shift hx hn hi hi (by decide) (by decide) (by decide : 0<2)
    (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.joint_mild7_index_pos
#print axioms A211384Rounding.Prior.joint_mild7_shift
#print axioms A211384Rounding.Prior.joint_mild7_single
