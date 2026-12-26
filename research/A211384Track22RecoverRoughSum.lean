import A211384Track22RecoverRoughJump

/-!
# A positive proportion of the growth comes from the selected falls
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

structure PaidFall (z t i : ℕ) : Prop where
  left : z < i
  right : i ≤ t
  stays : Remains i
  fall : Q 2 i < Q 2 (i-1)
  term : a t ≤ 18*a i
  jump : a t < 18*z*(a i-a (i-1))

noncomputable def paidFalls (z t : ℕ) : Finset ℕ := by
  classical
  exact ((Ioc z t).filter Remains).filter (PaidFall z t)

theorem mem_paid : i ∈ paidFalls z t ↔ PaidFall z t i := by
  classical
  rw [paidFalls,mem_filter,mem_filter,mem_Ioc]
  exact ⟨And.right,fun hi => ⟨⟨⟨hi.left,hi.right⟩,hi.stays⟩,hi⟩⟩

theorem paid_mass (hz : 0 < z) (hl : 2*t ≤ 3*z) (hr : a t < 9*restSum z t) :
    a t < 36*∑ i ∈ paidFalls z t, (a i-a (i-1)) := by
  classical
  let S := (Ioc z t).filter Remains
  let T := S.filter (fun i => ¬PaidFall z t i)
  have ht : T ⊆ Ioc z t := (filter_subset ..).trans (filter_subset ..)
  have hb (i) (hi : i ∈ T) :
      18*z*badJump 2 i ≤ a t+18*z*tinyJump 2 (a t) i := by
    obtain ⟨hs,he⟩ := mem_filter.mp hi
    obtain ⟨hx,hy⟩ := mem_Ioc.mp (ht hi)
    unfold tinyJump
    split
    · rename_i ha
      by_cases hh : Q 2 i < Q 2 (i-1)
      · rw [badJump,if_pos hh]
        exact (le_of_not_gt fun hg =>
          he ⟨hx,hy,(mem_filter.mp hs).2,hh,ha,hg⟩).trans (Nat.le_add_right ..)
      rw [badJump,if_neg hh,Nat.mul_zero]
      omega
    exact Nat.le_add_left ..
  have hh := sum_le_sum hb
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at hh
  have hc := card_le_card ht
  rw [Nat.card_Ioc] at hc
  have hf := Nat.mul_le_mul_right (a t) (show 2*T.card ≤ z by omega)
  have hg := Nat.mul_le_mul_left z (tiny_sum 2 (a t) z t).1
  have he := hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset ht)) _)
  rw [Nat.mul_assoc] at hf
  rw [Nat.mul_left_comm z 18] at hg
  rw [Nat.mul_assoc 18,Nat.mul_assoc 18] at he
  have hw : 36*(∑ i ∈ T, badJump 2 i) ≤ 3*a t := by
    apply Nat.le_of_mul_le_mul_left _ hz
    rw [Nat.mul_left_comm z 36,Nat.mul_left_comm z 3]
    omega
  have ha : (∑ i ∈ paidFalls z t, badJump 2 i) + (∑ i ∈ T, badJump 2 i) = restSum z t :=
    sum_filter_add_sum_filter_not S (PaidFall z t) (badJump 2)
  have hx : (∑ i ∈ paidFalls z t, badJump 2 i) =
      ∑ i ∈ paidFalls z t, (a i-a (i-1)) := by
    apply sum_congr rfl
    intro i hi
    exact if_pos (mem_paid.mp hi).fall
  rw [hx] at ha
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.mem_paid
#print axioms A211384Rounding.LastFall.paid_mass
