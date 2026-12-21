import A211384Track22FiniteJointLossMildDuoHigh

/-!
# Separated and very large prime pairs give too little growth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_duo_split (_hr : 0<r) (hs : 0<s)
    (hr' : 17*(2*r)≤7*z) (hs' : 2*s≤r) :
    Q 2 r*Q 2 s≤jointMargin z := by
  have hh := Nat.le_mul_of_pos_right (Q 2 s) (positive hs)
  rw [quot] at hh
  have hv := le_trans hh (term_mono hs')
  have ht := Nat.mul_le_mul_left (Q 2 r) hv
  rw [quot] at ht
  exact le_trans ht (term_mono (by clear * - hr';omega : 2*r≤7*z/17))

theorem Prior.joint_duo_wide (h : Prior n) (hn : z≤n) (hr : 1<r) (hs : 0<s)
    (_hh : r≤s) (hr' : 17*(6*r)≤7*z) (hs' : 2*s≤3*r) :
    Q 2 r*Q 2 s≤jointMargin z := by
  have hi := h.origin_join (by decide : 0<2) hr (by decide : 0<3)
    (.inr (by decide)) hs' (le_refl _) (by clear * - hn hr' hr;omega)
  have hu := Nat.le_mul_of_pos_right (Q 2 s) (positive hs)
  rw [quot] at hu
  exact le_trans (Nat.mul_le_mul_left _ hu)
    (le_trans hi (term_mono (by clear * - hr';omega : 2*(3*r)≤7*z/17)))

end A211384Rounding
#print axioms A211384Rounding.joint_duo_split
#print axioms A211384Rounding.Prior.joint_duo_wide
