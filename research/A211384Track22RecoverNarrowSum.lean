import A211384Track22RecoverNarrowJoint

/-!
# The total cost on indices with simultaneous strict decreases
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

noncomputable def jointCharge (i : ℕ) : ℕ := by
  classical
  exact if DoubleFall i then a i-a (i-1) else 0

theorem joint_step (i : ℕ) :
    pairValue i * a (i+1) ≤ pairValue (i+1) * (a i + jointCharge (i+1)) := by
  by_cases he : DoubleFall (i+1)
  · rw [jointCharge,if_pos he,Nat.add_sub_cancel]
    have hh := increases i
    rw [Nat.add_sub_of_le hh.le]
    exact Nat.mul_le_mul_right _ (pairValue_mono (by omega))
  rw [jointCharge,if_neg he,Nat.add_zero (a i)]
  simpa only [Nat.add_sub_cancel] using pair_capture he

theorem joint_cost (hx : 0 < x) (hy : x ≤ y) :
    pairValue x * a y ≤ pairValue y * (a x + ∑ i ∈ Ioc x y, jointCharge i) := by
  induction y,hy using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    have hs : Ioc x (y+1) = insert (y+1) (Ioc x y) := by
      ext i
      simp only [mem_Ioc,mem_insert]
      omega
    rw [hs,sum_insert (by simp),Nat.add_comm (jointCharge _),←Nat.add_assoc]
    apply Nat.le_of_mul_le_mul_left _ (pairValue_pos (by omega : 0 < y))
    rw [Nat.mul_left_comm (pairValue y), Nat.mul_left_comm (pairValue y) (pairValue (y+1))]
    apply (Nat.mul_le_mul_left _ (joint_step y)).trans
    rw [Nat.mul_left_comm (pairValue x)]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_add,Nat.mul_add (pairValue y)]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (pairValue_mono hy))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.joint_step
#print axioms A211384Rounding.LastFall.joint_cost
