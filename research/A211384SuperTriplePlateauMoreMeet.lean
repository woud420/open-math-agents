import A211384SuperTripleWalkGrowth
import A211384SuperTriplePlateauMoreBasic
import A211384SuperTriplePlateauMoreShift

/-!
# Bounding a product using a shifted prime

Let p be prime and d divide p−1. For z divisible by d, use
the common multiples pz and (p−1)z/d. Since a(p),a(p−1)
are coprime, the products lose no common factor.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

variable {z u v b : ℕ}

theorem double_bound (ht : t.Prime) (ht₀ : 3 ≤ t)
    (hp : p.Prime) (hp₀ : 3 ≤ p) (hm : m < p)
    (hz : t ≤ z) (hu : 0 < u) (h₁ : p-1 ∣ u) (h₂ : z ∣ u)
    (h₃ : p*z ≤ y) (h₄ : m ≤ t^2) (h₅ : t^2*(t+1) ≤ y) :
    a m^5 < a y^3 * a u := by
  have h₀ := increasing.monotone hz
  have h := meet hp hp₀ hm (ht.pos.trans_le hz) hu h₁ h₂ h₃
  have hc := (Nat.pow_le_pow_left (increasing.monotone h₄) 3).trans_lt (cubic ht ht₀)
  have hs := hc.trans_le (Nat.mul_le_mul ((gap ht ht₀).2.trans h₀)
    (Nat.pow_le_pow_left (increasing.monotone h₅) _))
  by_cases hmp : 0 < m
  · calc
      _ = a m^2 * a m^3 := by ring
      _ < a m^2 * (a z * a y^2) := Nat.mul_lt_mul_of_pos_left hs (pow_pos (apos hmp) _)
      _ = a m^2 * a z * a y^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ h).trans_eq (by ring)
  rw [show m=0 by omega, show a 0=0 by decide,zero_pow (by decide)]
  exact Nat.mul_pos (pow_pos (apos ((Nat.mul_pos hp.pos (ht.pos.trans_le hz)).trans_le h₃)) _)
    (apos hu)

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.double_bound
