import A211384Track22RecoverJumpRest

/-!
# Counting only the indices that remain
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

noncomputable def tinyJump (p b i : ℕ) :=
  if b ≤ 18*a i then 0 else badJump p i

theorem tiny_sum (p b z t : ℕ) : 18 * ∑ i ∈ Ioc z t, tinyJump p b i ≤ b ∧
    ∑ i ∈ Ioc z t, tinyJump p b i ≤ a t := by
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
      by_cases hc : b ≤ 18*a (t+1)
      · rw [tinyJump,if_pos hc,zero_add]
        omega
      rw [tinyJump,if_neg hc]
      have hh : badJump p (t+1) ≤ a (t+1)-a t := by
        rw [badJump,Nat.add_sub_cancel]
        split <;> omega
      omega
    rw [Ioc_eq_empty (by omega : ¬z < t+1)]
    simp


theorem rest_top (hh : a t < 9*restSum z t) :
    ∃ i, z < i ∧ i ≤ t ∧ Remains i ∧ Q 2 i < Q 2 (i-1) ∧ a t ≤ 18*a i ∧
      a t < 18*(t-z)*(a i-a (i-1)) := by
  classical
  let S := (Ioc z t).filter Remains
  change a t < 9 * ∑ i ∈ S, badJump 2 i at hh
  by_contra! he
  have hv (i : ℕ) (hi : i ∈ S) :
      18*(t-z)*badJump 2 i ≤ a t + 18*(t-z)*tinyJump 2 (a t) i := by
    obtain ⟨hi',hr⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi'
    rw [tinyJump]
    split
    · rename_i hs
      by_cases hd : Q 2 i < Q 2 (i-1)
      · rw [badJump,if_pos hd]
        exact (he i hl hu hr hd hs).trans (Nat.le_add_right ..)
      rw [badJump,if_neg hd,Nat.mul_zero]
      exact Nat.zero_le _
    exact Nat.le_add_left ..
  have hx := sum_le_sum hv
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at hx
  have hs : S ⊆ Ioc z t := filter_subset _ _
  have hc := card_le_card hs
  rw [Nat.card_Ioc] at hc
  have hi := hx.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hc)
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hs)))
  rw [Nat.mul_comm 18,Nat.mul_assoc,Nat.mul_assoc,←Nat.mul_add] at hi
  by_cases ht : z < t
  · have := Nat.le_of_mul_le_mul_left hi (by omega)
    have := (tiny_sum 2 (a t) z t).1
    omega
  have : S=∅ := by simp [S,Ioc_eq_empty ht]
  rw [this,sum_empty,Nat.mul_zero] at hh
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.tiny_sum
#print axioms A211384Rounding.LastFall.rest_top
