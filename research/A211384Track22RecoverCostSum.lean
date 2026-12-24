import A211384Track22RecoverCostRange

/-!
# Summing small terms separately from all jumps below a common price
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem cost_sum (h : FirstTie n z x y) (hz : 6 ≤ z)
    (hl : 4*b ≤ 3*z)
    (hh : ¬ ∃ i, z < i ∧ i ≤ 2*b ∧ Q 2 i < Q 2 (i-1) ∧
      a (2*b) ≤ 18*a i ∧ 4*a b < a i-a (i-1) ∧ ShiftTriple i) :
    18 * ∑ i ∈ Ioc z (2*b), badJump 2 i ≤
      18*((2*b-z)*(4*a b)) + a (2*b) := by
  have hn := h.floor
  have hv (i : ℕ) (hi : i ∈ Ioc z (2*b)) :
      badJump 2 i ≤ 4*a b + tinyJump 2 (a (2*b)) i := by
    obtain ⟨hx,hy⟩ := mem_Ioc.mp hi
    unfold tinyJump
    split
    · rename_i ha
      unfold badJump
      split
      · rename_i hd
        by_contra! hg
        have hs : ¬ShiftTriple i := fun hs => hh ⟨i,hx,hy,hd,ha,by omega,hs⟩
        have := h.simple_modulus (by omega : 1 < i) (by omega) hy hs
        have := step_le (by omega : 3 ≤ i)
        omega
      exact Nat.zero_le _
    exact Nat.le_add_left ..
  have hx := sum_le_sum hv
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Ioc] at hx
  have := (tiny_sum 2 (a (2*b)) z (2*b)).1
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.cost_sum
