import A211384Track22ActualFloorCap
import A211384Track22Cut

/-!
# Fitting two prescribed multiples into an interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

def firstMult (x k : ℕ) : ℕ := (x/k+1)*k

theorem firstMult_le (hd : k ∣ y) (hl : x < y) : firstMult x k ≤ y := by
  have hk := Nat.pos_of_dvd_of_pos hd (show 0 < y by omega)
  obtain ⟨u,rfl⟩ := hd
  rw [Nat.mul_comm k u] at hl ⊢
  exact Nat.mul_le_mul_right k ((Nat.div_lt_iff_lt_mul hk).mpr hl)

theorem ordered_multiples (hl : l ≤ x) (h₁ : x < y) (h₂ : y < z) (hu : z < u)
    (hk : k ∣ y) (hd : d ∣ z) :
    firstMult l k < roundTo (u-1) d :=
  ((firstMult_le hk (hl.trans_lt h₁)).trans_lt h₂).trans_le
    ((round_ge hd).mpr (by omega))

theorem block_multiples (hl : l ≤ x) (h₁ : x < y) (h₂ : y < z) (hu : z < u)
    (hk : k ∣ y) (hd : d ∣ z) (hb : b ≤ z-y) (hc : c ≤ y-x) (hv : v ≤ u-z) :
    firstMult (l+c-1) k + b ≤ roundTo (u-v) d := by
  have hh := firstMult_le hk (show l+c-1 < y by omega)
  exact (show firstMult (l+c-1) k + b ≤ z by omega).trans ((round_ge hd).mpr (by omega))

theorem product_divisor (x y : ℕ) : Nat.lcm (a x) (a y) ∣ a (x*y) :=
  Nat.lcm_dvd (divides (Nat.dvd_mul_right ..)) (divides (Nat.dvd_mul_left ..))

def insideLow (p t : ℕ) := Nat.lcm (a t) (a (p-1))
def insideHigh (p t : ℕ) := Nat.lcm (a (t-1)) (a (p+1))

theorem window_fit (hu : 1 < t) (ht : t < p) (hv : p+1 < 2*t)
    (hl : l ≤ a ((t-1)*p)) (hh : a (t*p) ≤ u) :
    firstMult l (insideLow p t) < roundTo (u-1) (insideHigh p t) := by
  obtain ⟨h₁,h₂,h₃⟩ := interleave hu ht hv
  exact ordered_multiples hl (strict_index h₁) (strict_index h₂) ((strict_index h₃).trans_le hh)
    (product_divisor ..) (product_divisor ..)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.firstMult_le
#print axioms A211384Rounding.LastFall.ordered_multiples
#print axioms A211384Rounding.LastFall.block_multiples
#print axioms A211384Rounding.LastFall.product_divisor
#print axioms A211384Rounding.LastFall.window_fit
