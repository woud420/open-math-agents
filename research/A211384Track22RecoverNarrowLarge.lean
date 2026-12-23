import A211384Track22RecoverNarrowMass

/-!
# Extracting the costly simultaneous decrease from the two interval bounds
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem FirstTilt.joint_mass (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (ht : z ≤ t) (hl : 2*t ≤ 3*z) (hu : 3*t ≤ y)
    (hm : modulus y ≤ b*a q) (hq : q ≤ z) (hh : 24*a q ≤ a t) (hb : b ≤ 13) :
    a t < 29 * ∑ i ∈ Ioc z t, jointCharge i := by
  let S := ∑ i ∈ Ioc z t, jointCharge i
  have hd := (h.loss_cost hy).1
  have he := h.joint_bill hy ht hl hu hm
  have hk := Nat.le_mul_of_pos_left (a z) hd
  have hg := (Nat.mul_le_mul_right _ hk).trans_lt he
  have hw := hg.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))
  change a z * a t < 13*a q*(a z+S) at hw
  have hs := Nat.mul_le_mul_right S (term_mono hq)
  have hf := Nat.mul_le_mul_left (a z) hh
  have hx : a z * a t < a z * (29*S) := by nlinarith only [hw,hs,hf]
  exact Nat.lt_of_mul_lt_mul_left hx

theorem joint_heavy (hh : a t < 29 * ∑ i ∈ Ioc z t, jointCharge i) :
    ∃ i, z < i ∧ i ≤ t ∧ DoubleFall i ∧ a t < 29*(t-z)*(a i-a (i-1)) := by
  classical
  by_contra! he
  have hv (i : ℕ) (hi : i ∈ Ioc z t) : 29*(t-z)*jointCharge i ≤ a t := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    by_cases hd : DoubleFall i
    · rw [jointCharge,if_pos hd]
      exact he i hl hu hd
    rw [jointCharge,if_neg hd,Nat.mul_zero]
    exact Nat.zero_le _
  have hx := sum_le_sum hv
  rw [←mul_sum,sum_const,smul_eq_mul,Nat.card_Ioc,Nat.mul_comm 29, Nat.mul_assoc] at hx
  by_cases ht : z < t
  · exact hh.not_ge (Nat.le_of_mul_le_mul_left hx (by omega))
  rw [Ioc_eq_empty ht,sum_empty,Nat.mul_zero] at hh
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.joint_mass
#print axioms A211384Rounding.LastFall.joint_heavy
