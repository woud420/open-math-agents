import A211384Track21GcdWindowExact
import A211384Track21Far

/-!
# Strictness of the earlier rectangle throughout the certified range

This rules out the equality obstruction at a small cofactor.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem strict_deleted (hp : p.Prime) (_hq : q.Prime)
    (hx : 1<x) (ho : p≤q) (ho' : p≠2 ∨ q≠2)
    (hl : 5000000<p*(q*x)) (hu : q*x≤5000000) :
    mult p x< mult p (q*x) := by
  have hp₂ := hp.two_le
  by_cases h : p=2
  · subst p
    exact range_2 hx (Nat.mul_le_mul_right _ (by omega)) hl.le hu
  by_cases h' : p=3
  · subst p
    exact range_3 hx (Nat.mul_le_mul_right _ ho) hl.le hu
  by_cases h'' : p=5
  · subst p
    exact range_5 hx (Nat.mul_le_mul_right _ ho) hl.le hu
  have h₇ : 7≤p := by have := hp.eq_two_or_odd; omega
  have h₀ : a (q*x)^2 < a (p*(q*x)) := by
    by_cases h₁ : 5000000≤7*(q*x)
    · exact (range_7 h₁ hu).trans_le (increasing.monotone (Nat.mul_le_mul_right _ h₇))
    exact far_monotone (by omega : q*x≤1165709) hl far_base
  have h₁ := Nat.le_mul_of_pos_right (mult p x) (pos _ (by omega : 0<x))
  rw [←mult_eq] at h₁
  rw [sq,mult_eq p (q*x)] at h₀
  exact (h₁.trans (increasing.monotone (Nat.mul_le_mul_right x ho))).trans_lt
    (Nat.lt_of_mul_lt_mul_right h₀)

theorem TopBase.small_finite (h : TopBase p q (r*x))
    (hr : r.Prime) (hrq : r<q) (ho : ¬2∣p ∨ ¬2∣r)
    (hx : 1<x) (hz : 26≤r*x)
    (hs : ∀ s ∈ (r*x).primeFactors, s≠p → s=r)
    (hb : 2*upperG p q (r*x) ≤ factorG p q (r*x))
    (ho' : p≤q) (hl : 5000000<p*(q*x)) (hu : q*x≤5000000)
    (hi : 3*beforeLast p (r*x)≤a (p*(r*x-1))) (hq : narrow q (r*x)) :
    Bad (r*x) ∧ Earlier (p*q*(r*x)) :=
  h.small_side_descent hr hrq ho hx hz hs hb
    (.inr (.inl (strict_deleted h.hp h.hq hx ho' h.ho hl hu))) hi hq

end A211384Track20
#print axioms A211384Track20.strict_deleted
#print axioms A211384Track20.TopBase.small_finite
