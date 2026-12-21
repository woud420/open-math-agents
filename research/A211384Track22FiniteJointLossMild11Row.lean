import A211384Track22FiniteJointLossMild11

/-!
# The cost of one deletion at a larger second prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointMild11Pair (p q x b i : Nat) := jointMildQ p b x i * jointMild7Q p q x i

theorem Prior.joint_mild11_row (h : Prior n) (hp : 5≤p) (ho : ¬2∣p) (hn : p*x≤n)
    (hi : JointMild7Index x i) (hb : 0<b) (hq : p*b<q) (hh : q≤ i) :
    17*jointMild11Pair p q x b i≤a (p*x-1) := by
  have h₀ := hi.2
  have h₁ := Nat.le_mul_of_pos_right p hb
  have h₂ := Nat.mul_div_cancel' hi.1
  have h₃ := Nat.mul_le_mul_right (x/i) hq.le
  rw [Nat.mul_assoc p b] at h₃
  unfold jointMild11Pair jointMild7Q
  rw [Nat.mul_comm 17,Nat.mul_comm (jointMildQ _ _ _ _),Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (joint_mild7_index_pos hi hb)))
  unfold jointMildQ
  rw [quot]
  split
  · rename_i he
    have h₄ := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hq hh) (by omega : 0<x/i)
    rw [Nat.mul_assoc p b] at h₄
    have h₅ := Nat.mul_lt_mul_of_pos_left (show p*(b*(x/i))<x by omega)
      (by omega : 0<p)
    exact h.origin_join (by omega) (by omega) (Nat.mul_pos (by omega : 0<p) hb)
      (.inl ho) (le_of_eq (Nat.mul_assoc ..).symm) (by rw [Nat.mul_assoc p b];omega) (by omega)
  rename_i he
  have h₄ := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hh (Ne.symm he)) (by omega : 0<x/i)
  have h₅ := Nat.mul_lt_mul_of_pos_left (show q*(x/i)<x by omega) (by omega : 0<p)
  exact le_trans (Nat.mul_le_mul_left _ (term_mono h₃))
    (by rw [quot];exact term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_mild11_row
