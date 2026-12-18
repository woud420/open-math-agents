import A211384Aligned21Prime

/-!
# Exact rounding at a prime divisor of the upper cofactor
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem prime_least (h : Aligned n p q l V) (hs : s.Prime)
    (hz : a s∣z*a p) (hx : a (s*p-1)<z*a p) :
    mult s p≤z := by
  have hp := h.odd
  have hl := hp.trans (Nat.le_mul_of_pos_left p hs.pos)
  have h₀ := (A211384Edge.semi_upper hs h.left).trans
    (Nat.lcm_dvd hz (dvd_mul_left _ _))
  have h₁ := recurrence (s*p) hl
  change a (s*p)=(a (s*p-1)/M (s*p)+1)*M (s*p) at h₁
  obtain ⟨w,hw⟩ := h₀
  rw [mul_comm (M (s*p))] at hw
  have h₂ : a (s*p-1) / M (s*p)<w := by
    by_contra! hh
    have := Nat.mul_le_mul_right (M (s*p)) hh
    have := Nat.div_mul_le_self (a (s*p-1)) (M (s*p))
    omega
  apply Nat.le_of_mul_le_mul_right _ (pos _ h.left.pos)
  rw [←mult_eq,h₁,hw]
  exact Nat.mul_le_mul_right _ h₂

theorem rise_iff (h : Aligned n p q l V) (hl : r*s=l+1)
    (hs : s.Prime) :
    mult s (p-1)=mult s p ↔
      a s∣ mult s (p-1) ∧ a (s*p-1)<a (s*(p-1))+mult s (p-1) := by
  have hp := h.odd
  have aux : mult s (p-1)*a p=a (s*(p-1))+mult s (p-1) := by
    rw [OMA.A211384.prime_increment _ hp h.left,mul_add,mul_one,←mult_eq]
  constructor
  · intro hz
    refine ⟨hz.symm ▸ scale_constant_dvd h.odd h.left hz,?_⟩
    rw [←aux,hz,←mult_eq]
    exact increasing (by have := Nat.mul_pos hs.pos h.left.pos;omega)
  rintro ⟨hd,hc⟩
  rw [←aux] at hc
  exact le_antisymm (h.reverse_factor hl).2.1 (h.prime_least hs (dvd_mul_of_dvd_left hd _) hc)

theorem prime_round (h : Aligned n p q l V) (hl : r*s=l+1)
    (hs : s.Prime) (hw : a (s*p-1)<a (s*(p-1))+mult s (p-1)) :
    (mult s (p-1)=mult s p ↔ a s∣ mult s (p-1)) ∧
    (∀ z, mult s (p-1)≤z → a s∣z*a p → mult s p≤z) := by
  have hp := h.odd
  refine ⟨(h.rise_iff hl hs).trans (and_iff_left (by omega)),?_⟩
  intro z hz hd
  apply h.prime_least hs hd
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ hz)
  rw [OMA.A211384.prime_increment _ hp h.left,mul_add,mul_one,←mult_eq]
  omega

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.prime_least
#print axioms A211384Reflect19.Aligned.rise_iff
#print axioms A211384Reflect19.Aligned.prime_round
