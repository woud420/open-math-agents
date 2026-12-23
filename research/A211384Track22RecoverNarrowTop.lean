import A211384Track22RecoverNarrowDrops

/-!
# Selecting a simultaneous fall with both a large term and a large jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

noncomputable def lowCharge (b i : ℕ) :=
  if b ≤ 58*a i then 0 else jointCharge i

theorem low_sum (b z t : ℕ) : 58 * ∑ i ∈ Ioc z t, lowCharge b i ≤ b ∧
    ∑ i ∈ Ioc z t, lowCharge b i ≤ a t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : z ≤ t
    · have hs : Ioc z (t+1) = insert (t+1) (Ioc z t) := by
        ext i
        simp only [mem_Ioc,mem_insert]
        omega
      rw [hs,sum_insert (by simp)]
      have hv := increases t
      by_cases hc : b ≤ 58*a (t+1)
      · rw [lowCharge,if_pos hc,zero_add]
        omega
      rw [lowCharge,if_neg hc]
      have hh : jointCharge (t+1) ≤ a (t+1)-a t := by
        rw [jointCharge,Nat.add_sub_cancel]
        split <;> omega
      omega
    rw [Ioc_eq_empty (by omega : ¬z < t+1)]
    simp

theorem joint_top (hh : a t < 29 * ∑ i ∈ Ioc z t, jointCharge i) :
    ∃ i, z < i ∧ i ≤ t ∧ DoubleFall i ∧ a t ≤ 58*a i ∧
      a t < 58*(t-z)*(a i-a (i-1)) := by
  classical
  by_contra! he
  have hv (i : ℕ) (hi : i ∈ Ioc z t) :
      58*(t-z)*jointCharge i ≤ a t + 58*(t-z)*lowCharge (a t) i := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    rw [lowCharge]
    split
    · rename_i hs
      by_cases hd : DoubleFall i
      · rw [jointCharge,if_pos hd]
        exact (he i hl hu hd hs).trans (Nat.le_add_right ..)
      rw [jointCharge,if_neg hd,Nat.mul_zero]
      exact Nat.zero_le _
    exact Nat.le_add_left ..
  have hx := sum_le_sum hv
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Ioc,←mul_sum,
    Nat.mul_comm 58,Nat.mul_assoc,Nat.mul_assoc,←Nat.mul_add] at hx
  by_cases ht : z < t
  · have := Nat.le_of_mul_le_mul_left hx (by omega)
    have := (low_sum (a t) z t).1
    omega
  rw [Ioc_eq_empty ht,sum_empty,Nat.mul_zero] at hh
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.low_sum
#print axioms A211384Rounding.LastFall.joint_top
