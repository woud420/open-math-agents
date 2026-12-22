import A211384Track22ActualBudget
import A211384Track22Semi

/-!
# A modulus at the crossing cannot be covered by two small terms
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

structure Critical (b c d i j t : ℕ) : Prop extends FirstSlow b c d i j where
  lo : b^(j-1) < t
  hi : t < b^j
  atExit : Exit b (b^j) (R b j+1) t
  small : a t ≤ R b j*modulus t
  heavy : weight b c j ≤ R b j^2*(c*modulus t)

theorem critical (hb : IsPrime b) (hd : 2 ≤ d) (hi : d < i) (hx : b^i ≤ x)
    (hy : x ≤ y) (hv : weight b c i ≤ R b i^(i-d)) (hs : a (x*y) ≤ c*a x*a y) :
    ∃ j t, Critical b c d i j t ∧ b^(j+1) ≤ x*y := by
  obtain ⟨j,h,_,hu⟩ := first_slow hb.large hd hi hx hy hv hs
  obtain ⟨t,ht,ht',he,ha,hm⟩ := h.cross hb
  exact ⟨j,t,⟨h,ht,ht',he,ha,hm⟩,hu⟩

theorem Critical.pair_limit (h : Critical b c d i j t) (hd : 3 ≤ d)
    (hk : i ≤ k) (hl : i ≤ l)
    (hx : b^(k-1) ≤ x) (hy : b^(l-1) ≤ y) (he : x*y = t)
    (hx' : x ≤ b^k) (hy' : y ≤ b^l) : a x*a y < modulus t := by
  have hs := h.start
  have hn := (Nat.mul_le_mul hx hy).trans_lt (he.le.trans_lt h.hi)
  rw [←Nat.pow_add] at hn
  have hh : k-1+(l-1) < j := by
    apply lt_of_not_ge
    intro hu
    exact hn.not_ge (Nat.pow_le_pow_right (by have := h.base;omega) hu)
  apply lt_of_not_ge
  intro hm
  have hu := h.toFirstSlow.pair hl hk (by omega) hy' hx'
  exact hu.not_ge (h.heavy.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)))

theorem Critical.semi (h : Critical b c d i j t) (hd : 3 ≤ d)
    (hp : IsPrime p) (hq : IsPrime q) (he : p*q=t) (hl : p ≤ q) :
    p < b^(i-1) := by
  apply lt_of_not_ge
  intro hx
  obtain ⟨h₁,h₂,h₃⟩ := power_window h.base hx
  obtain ⟨h₄,h₅,h₆⟩ := power_window h.base (hx.trans hl)
  have hh := h.pair_limit hd (by omega : i ≤ Nat.log b p+1)
    (by omega : i ≤ Nat.log b q+1) (by simpa using h₂) (by simpa using h₅) he h₃.le h₆.le
  rw [←he] at hh
  exact hh.not_ge (semi_mod hp hq)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.critical
#print axioms A211384Rounding.LastFall.Critical.pair_limit
#print axioms A211384Rounding.LastFall.Critical.semi
