import A211384SuperTripleInteriorStep
import A211384SuperTripleGridModel

/-!
# Counting multipliers whose lifted increment is not small
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

open Finset Uniform.Grid

def exceptions2 (s : Finset ℕ) (d : ℕ) := s.filter fun p =>
  a d * a (p*(d-1))^2 ≤ a (d-1)*a (p*d)^2

theorem falls {s : Finset ℕ} (hp : p ∈ s) (he : p ∉ exceptions2 s d)
    (hd : 1<d) :
    Q p d < Q p (d-1) ∧ Q p d^2 * a d < Q p (d-1)^2 * a (d-1) := by
  have h := lt_of_not_ge (fun hh => he (mem_filter.mpr ⟨hp,hh⟩))
  have h₀ : Q p d^2*a d < Q p (d-1)^2*a (d-1) := by
    rw [←mul_Q,←mul_Q,mul_pow,mul_pow] at h
    apply Nat.lt_of_mul_lt_mul_right (a:=a d*a (d-1))
    convert h using 1 <;> ring
  refine ⟨lt_of_not_ge ?_,h₀⟩
  intro hh
  exact h₀.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_left hh 2)
    (increasing.monotone (by omega)))

theorem count_step {s : Finset ℕ} (hs : ∀ p ∈ s, 0<p) (hd : 1<d) :
    ((exceptions2 s d).card:ℝ) * (f d - f (d-1)) ≤
      2 * ((∑ p ∈ s, f (p*d)) - ∑ p ∈ s, f (p*(d-1))) := by
  let g (p : ℕ) := f (p*d) - f (p*(d-1))
  have hg (p : ℕ) (hp : p ∈ s) : 0≤g p :=
    sub_nonneg.mpr (f_mono (Nat.mul_pos (hs p hp) (by omega))
      (Nat.mul_le_mul_left p (by omega)))
  have ht : exceptions2 s d ⊆ s := filter_subset ..
  calc
    _ = ∑ _p ∈ exceptions2 s d, (f d - f (d-1)) := by simp [mul_sub]
    _ ≤ ∑ p ∈ exceptions2 s d, 2*g p := by
      apply sum_le_sum
      intro p hp
      have h₀ := (mem_filter.mp hp).2
      have h₁ := hs p (ht hp)
      have h₂ := apos (show 0<d by omega)
      have h₃ := apos (show 0<d-1 by omega)
      have h₄ := apos (Nat.mul_pos h₁ (show 0<d by omega))
      have h₅ := apos (Nat.mul_pos h₁ (show 0<d-1 by omega))
      have h := L_mono (Nat.mul_pos h₂ (pow_pos h₅ 2)) h₀
      rw [L_mul h₂ (pow_pos h₅ 2),L_mul h₃ (pow_pos h₄ 2),L_pow,L_pow] at h
      unfold g f
      push_cast at h
      linarith
    _ ≤ ∑ p ∈ s, 2*g p := sum_le_sum_of_subset_of_nonneg ht
      (fun p hp _ => mul_nonneg (by norm_num) (hg p hp))
    _ = _ := by rw [←mul_sum,←sum_sub_distrib]

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.falls
#print axioms SuperGrowth.Triple.Interior.count_step
