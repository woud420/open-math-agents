import A211384DilationPrimeReset
import A211384TriPowers

/-!
# A prime two indices back requires a large missing cofactor
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y m r q j b : ℕ}

theorem LightPair.prime_cover (h : LightPair x y) (ho : y≤x)
    (hy : 9 ≤ y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a x=q^j) (hp : (y-2).Prime)
    (hm : y-1=2*m) (hb' : 0<b) (hb : A211384Edge.CofactorCover m b) :
    incrementAt x*incrementAt y < b ∧
      incrementAt x*incrementAt y*(2*a (m-1)+3) ≤ b*a m := by
  let P := incrementAt x*incrementAt y
  obtain ⟨_,h₁,_⟩ := h.prime_reset ho hy hg hq ha hp
  rw [hm] at h₁
  have h₂ : 0 < m := by omega
  have h₄ := h₁.trans (Nat.le_of_dvd (Nat.mul_pos hb' (pos _ h₂)) (hb.modulus h₂))
  have h₅ := increasing (show m < y-2 by omega)
  have h₆ := A211384Prong.double_le (show 0 < m-1 by omega)
  have h₇ := increasing (show 2*(m-1)<y-2 by omega)
  refine ⟨Nat.lt_of_mul_lt_mul_right (?_ : P*a m < b*a m),
    (Nat.mul_le_mul_left _ (by omega : 2*a (m-1)+3≤a (y-2)+2)).trans h₄⟩
  exact (Nat.mul_lt_mul_of_pos_left (by omega : a m<a (y-2)+2) (by
    have hp : 1<P := h.jump
    omega)).trans_le h₄

theorem LightPair.no_safe_tail (h : LightPair x y) (ho : y≤x)
    (hy : 26 ≤ y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a x=q^j) (hp : (y-2).Prime)
    (hr : r.Prime) :
    y≠2*r+1 ∧ y≠4*r+1 := by
  have h₀ := h.jump
  constructor
  · intro he
    have hc := A211384Edge.cover_pow_prime hr 0
    rw [pow_zero,one_mul,show mult 2 1=3 by decide] at hc
    have h₁ := (h.prime_cover ho (by omega) hg hq ha hp (by omega) (by decide : 0<3) hc).2
    have h₂ := OMA.A211384.prime_increment r (by omega) hr
    have := Nat.mul_le_mul_right (2*a (r-1)+3) h₀
    omega
  intro he
  have hc := A211384Edge.cover_pow_prime hr 1
  rw [pow_one,show mult 2 2=2 by decide] at hc
  have h₁ := (h.prime_cover ho (by omega) hg hq ha hp (by omega) (by decide : 0<2) hc).1
  omega

end A211384Global
#print axioms A211384Global.LightPair.prime_cover
#print axioms A211384Global.LightPair.no_safe_tail
