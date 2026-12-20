import A211384Track22FiniteJointLossStripFamily
import A211384Track22FiniteGreedyOriginForeign
import A211384Track22FiniteJointLossLevels

/-!
# A large prime-power excess over a baseline reaches an earlier greedy multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_above_level (hi : 0< i)
    (hv : b+jointLength i*w.factorization t < (a i).factorization t) :
    ∃ j, 0<j ∧ j∣i ∧ b<(a j).factorization t ∧
      w.factorization t<(multiplier j).factorization t := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hh : w.factorization t<(multiplier i).factorization t
    · exact ⟨i,hi,Nat.dvd_refl _,by omega,hh⟩
    have hm := multiplier_eq hi
    rw [←hm,joint_value_mul (mul_pos_of_step hi) (modulus_pos _)] at hv
    have hu : 1< i := by
      by_contra! h₁
      rw [←joint_value_mul (mul_pos_of_step hi) (modulus_pos _),hm,show i=1 by omega] at hv
      simp [show a 1=1 by decide] at hv
    have hp := joint_length_pos hu
    obtain ⟨j,hj,hji,hd,hv'⟩ : ∃ j, 0<j ∧ j< i ∧ j∣i ∧
      b+(jointLength i-1)*w.factorization t<(a j).factorization t := by
      by_contra! h₁
      have h₂ := origin_modulus_bound (t:=t) hi h₁
      have h₃ := Nat.sub_mul (jointLength i) 1 (w.factorization t)
      have h₄ := Nat.mul_le_mul_right (w.factorization t) hp
      rw [Nat.one_mul] at h₃ h₄
      omega
    have hc := Nat.mul_le_mul_right (w.factorization t)
      (Nat.le_sub_one_of_lt (joint_length_drops hj hji hd))
    obtain ⟨j',hj',hd',ha,hb⟩ := ih j hji hj (by omega)
    exact ⟨j',hj',Nat.dvd_trans hd' hd,ha,hb⟩

end A211384Rounding
#print axioms A211384Rounding.joint_above_level
