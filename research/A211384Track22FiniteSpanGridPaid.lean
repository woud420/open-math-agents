import A211384Track22FiniteSpanGridRise
import A211384Track22FiniteRungEarly

/-!
# Logarithmically many primes per scale on the opposite side
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem Peak.span_grid_paid (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q)
    (hu : 0<u) (hb : RungEarly q z u b) (hp : 0<b)
    (hm : 0<m) (hl : 7*12^k*b*a (z-1)^m≤a (z-1)^(2*k+1)) :
    RungPack z q u (m*u) := by
  have h₀ := Nat.two_pow_pos k
  have h₁ : b*a (z-1)^m<Q q z := by
    apply Nat.lt_of_mul_lt_mul_left (a:=7*12^k)
    rw [←Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt hl (h.span_grid_rise_pow hz hs hf hh hd hq)
  have h₂ : a (z-1)^m<residual (Q q z) b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    apply Nat.lt_of_lt_of_le h₁
    rw [Nat.mul_comm b]
    exact Nat.le_trans (Nat.le_of_eq (residual_mul ..).symm)
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd hp (Nat.gcd_dvd_right ..)))
  have h₃ := Nat.pow_lt_pow_left h₂ (by omega : u≠0)
  rw [←Nat.pow_mul] at h₃
  have he := h.step_resets (by omega) (by omega) hs hf
  have hf' := (h.symm.crossing (by omega)).reset he.2.2 he.2.1
    (by omega : 0<a (z-1)+2)
  have h₄ := Nat.mul_pos hm hu
  have h₅ : m*u-1+1=m*u := by omega
  have h₆ := h.symm.rung_rest (m:=m*u-1) hz (oneSided_swap hs) hf'
    (by rwa [slots_swap]) (by omega) hu hb (by rwa [h₅])
  rwa [h₅] at h₆

theorem Peak.span_grid_twice (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q)
    (hu : 0<u) (hb : RungEarly q z u b) (hp : 0<b)
    (hk : 0<k) (hl : 7*12^k*b≤a (z-1)) :
    RungPack z q u (2*k*u) := by
  apply h.span_grid_paid hz hs hf hh hd hq hu hb hp (by omega)
  rw [Nat.pow_succ']
  exact Nat.mul_le_mul_right _ hl

end A211384Rounding
#print axioms A211384Rounding.Peak.span_grid_paid
#print axioms A211384Rounding.Peak.span_grid_twice
