import A211384Track20NoNine
import A211384Track20SquareHalf

/-!
# Permutation of the exponents of a geometric block modulo an odd power plus one
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {R J E : ℕ}

def series (x t : ℕ) := ∑ i ∈ range t, x^i

theorem series_period (hJ : 0<J) (hc : J.Coprime E)
    (he : R^J ≡ 1 [MOD B]) :
    series (R^E) J ≡ series R J [MOD B] := by
  let f (i : ℕ) := E*i%J
  have hf : ∀ i∈range J, f i∈range J := fun i _ => mem_range.mpr (Nat.mod_lt _ hJ)
  have hi : Set.InjOn f (range J : Set ℕ) := by
    intro x hx y hy hh
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (show E*x ≡ E*y [MOD J] from hh)).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have hs : ∑ i ∈ range J, R^(f i) = series R J :=
    Finset.sum_nbij f hf hi
      (Finset.surjOn_of_injOn_of_card_le f (fun _ hx => hf _ hx) hi le_rfl)
      (fun _ _ => rfl)
  rw [←hs]
  apply Nat.ModEq.sum
  intro i _
  have hh := (he.pow (E*i/J)).mul_left (R^(E*i%J))
  rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div,pow_mul R E] at hh
  exact hh

theorem series_blocks (hR : 1<R) :
    series R (J*t)=series R J * series (R^J) t := by
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0<R-1)
  rw [series,geom_sum_mul_of_one_le (by omega : 1≤R),mul_right_comm,series,
    geom_sum_mul_of_one_le (by omega : 1≤R),mul_comm (R^J-1),series,
    geom_sum_mul_of_one_le (Nat.pow_pos (by omega : 0<R) : 1≤R^J),pow_mul]

theorem series_repeat (hJ : 0<J) (hc : J.Coprime E) (he : R^J ≡ 1 [MOD B])
    (hu : 1<R^E) :
    series (R^E) (J*t) ≡ series R J*t [MOD B] := by
  have h₁ : (R^E)^J ≡ 1 [MOD B] := by
    rw [←pow_mul,mul_comm,pow_mul]
    simpa using he.pow E
  have h₂ : series ((R^E)^J) t ≡ t [MOD B] := by
    have h₃ : series ((R^E)^J) t ≡ series 1 t [MOD B] :=
      Nat.ModEq.sum fun _ _ => h₁.pow _
    simpa [series] using h₃
  rw [series_blocks hu]
  exact (series_period hJ hc he).mul h₂

end A211384Track20
#print axioms A211384Track20.series_period
#print axioms A211384Track20.series_blocks
#print axioms A211384Track20.series_repeat
