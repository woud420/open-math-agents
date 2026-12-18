import A211384Track21Cofactor
import A211384Track21Span

/-!
# Excluding aligned bad steps through the full range of the larger prime
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}

theorem aligned_larger (h : Aligned n p q l V) : 5000001<q := by
  by_contra! hh
  have h₀ := aligned_cofactor h hh
  have h₁ := Nat.mul_le_mul_right (q-p) h₀
  have h₂ := h.cofactor.1
  have h₃ := h.order
  exact (aligned_size h).2.not_ge
    (span_eight (aligned_first_size h) (by omega) (by omega))

theorem aligned_bounds (h : Aligned n p q l V) :
    5000001<q ∧ 10000003<n ∧ 3333334<p := by
  have h₀ := aligned_larger h
  have h₁ := Nat.mul_le_mul_right q h.limits.2.1
  rw [←h.second] at h₁
  have h₂ := Nat.mul_le_mul_right (q-p) h.limits.2.1
  have := h.cofactor.1
  omega

end A211384Track20
#print axioms A211384Track20.aligned_larger
#print axioms A211384Track20.aligned_bounds
