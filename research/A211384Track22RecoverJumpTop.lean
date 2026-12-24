import A211384Track22RecoverJumpCover

/-!
# Selecting a large jump near the top of an interval of strict decreases
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

noncomputable def minorJump (p b i : ℕ) :=
  if b ≤ 6*a i then 0 else badJump p i

theorem minor_sum (p b z t : ℕ) : 6 * ∑ i ∈ Ioc z t, minorJump p b i ≤ b ∧
    ∑ i ∈ Ioc z t, minorJump p b i ≤ a t := by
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
      by_cases hc : b ≤ 6*a (t+1)
      · rw [minorJump,if_pos hc,zero_add]
        omega
      rw [minorJump,if_neg hc]
      have hh : badJump p (t+1) ≤ a (t+1)-a t := by
        rw [badJump,Nat.add_sub_cancel]
        split <;> omega
      omega
    rw [Ioc_eq_empty (by omega : ¬z < t+1)]
    simp

theorem jump_top (hh : a t < 3 * ∑ i ∈ Ioc z t, badJump p i) :
    ∃ i, z < i ∧ i ≤ t ∧ Q p i < Q p (i-1) ∧ a t ≤ 6*a i ∧
      a t < 6*(t-z)*(a i-a (i-1)) := by
  classical
  by_contra! he
  have hv (i : ℕ) (hi : i ∈ Ioc z t) :
      6*(t-z)*badJump p i ≤ a t + 6*(t-z)*minorJump p (a t) i := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    rw [minorJump]
    split
    · rename_i hs
      by_cases hd : Q p i < Q p (i-1)
      · rw [badJump,if_pos hd]
        exact (he i hl hu hd hs).trans (Nat.le_add_right ..)
      rw [badJump,if_neg hd,Nat.mul_zero]
      exact Nat.zero_le _
    exact Nat.le_add_left ..
  have hx := sum_le_sum hv
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Ioc,←mul_sum,
    Nat.mul_comm 6,Nat.mul_assoc,Nat.mul_assoc,←Nat.mul_add] at hx
  by_cases ht : z < t
  · have := Nat.le_of_mul_le_mul_left hx (by omega)
    have := (minor_sum p (a t) z t).1
    omega
  rw [Ioc_eq_empty ht,sum_empty,Nat.mul_zero] at hh
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.minor_sum
#print axioms A211384Rounding.LastFall.jump_top
