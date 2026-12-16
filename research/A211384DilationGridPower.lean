import A211384DilationGridScale

/-!
# Iterated growth at scale nineteen
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m n j : ℕ}

theorem global_nineteen (hm : 200 ≤ m) :
    216*a m < a (19*m) := by
  by_cases hl : 2^128 ≤ m
  · exact Grid.bound grid_16 (by decide) (by decide) hl (by omega)
  have h₀ := A211384Edge.forty_three hm (by omega)
  have h₁ := global_stable grid_four (by decide) (by decide)
    (by omega : 200 ≤ 4*m) (by decide) (by omega : 47*4*(4*m)≤40*(19*m))
  omega

theorem nineteen_stretch (hm : 200 ≤ m) (hj : 19^j*m ≤ n) :
    217^j*a m ≤ a n := by
  induction j generalizing n with
  | zero =>
    simpa using increasing.monotone hj
  | succ j ih =>
    rw [pow_succ',mul_assoc] at hj
    rw [pow_succ',mul_assoc]
    have h₁ := ih (n:=19^j*m) le_rfl
    have h₂ := global_nineteen (m:=19^j*m)
      (hm.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    rw [mult_eq 19] at h₂
    have h₃ := Nat.mul_le_mul_right (a (19^j*m)) (Nat.lt_of_mul_lt_mul_right h₂)
    rw [←mult_eq] at h₃
    exact (Nat.mul_le_mul_left 217 h₁).trans (h₃.trans (increasing.monotone hj))

theorem nineteen_uniform (hm : 200 ≤ m) (hn : m ≤ n) :
    217^(Nat.log 19 (n/m))*a m ≤ a n :=
  nineteen_stretch hm ((Nat.mul_le_mul_right m
    (Nat.pow_log_le_self 19 (Nat.div_pos hn (by omega)).ne')).trans (Nat.div_mul_le_self ..))

end A211384Global
#print axioms A211384Global.global_nineteen
#print axioms A211384Global.nineteen_stretch
#print axioms A211384Global.nineteen_uniform
