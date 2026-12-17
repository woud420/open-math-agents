import A211384SuperTripleOffsetExact

/-!
# Exact integer spacing for a doubling quotient bounded by any power
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

theorem exact_or_large (k C : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ p∈d.primeFactors, ∀ q∈d.primeFactors, p<q →
      ∀ t : ℕ, 2≤t → p*t≤q →
        t^k*a t*left d p q^2 < right d p q^2 ∨ t^C < Q 2 (d/q) := by
  filter_upwards [exact_multiple (2*C+k)] with d h p hp q hq ho t ht he
  apply or_iff_not_imp_right.mpr
  intro hu
  have hh := (h p hp q hq ho t ht he).trans_le
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (le_of_not_gt hu)) _)
  rw [pow_add,mul_pow,←pow_mul,mul_comm C 2,mul_assoc,mul_assoc] at hh
  exact Nat.lt_of_mul_lt_mul_left (by simpa only [mul_assoc] using hh :
    t^(2*C) * (t^k*a t*left d p q^2) < t^(2*C)*right d p q^2)

theorem floor_ratio (k C : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ p∈d.primeFactors, ∀ q∈d.primeFactors, p<q → 2*p≤q →
      Q 2 (d/q) ≤ (q/p)^C → (q/p)^k*a (q/p)*left d p q^2 < right d p q^2 := by
  filter_upwards [exact_or_large k C] with d h p hp q hq ho hs hv
  exact (h p hp q hq ho (q/p) ((Nat.le_div_iff_mul_le
    (Nat.prime_of_mem_primeFactors hp).pos).mpr hs) (Nat.mul_div_le q p)).resolve_right hv.not_gt

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.exact_or_large
#print axioms SuperGrowth.Triple.Offset.floor_ratio
