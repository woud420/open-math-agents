import A211384Odd17Range
import A211384MidLongLinks
import A211384MidBeyondThree
import A211384MidTripleNine

/-!
# Transfer at odd scales using consecutive multiples
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Odd17
open A211384GrowthTriple A211384Short.Triple
variable {p q r n m x y z t k u v d N G C B : ℕ}

open A211384Short.Mid

theorem odd_link {b : ℕ}
    (he : ¬Decrease (2*(p*q*r))) (hg : 0<G)
    (hc : Bridge p q r G C d k)
    (ht : 1<t) (hb : 0<b)
    (ho : ¬2∣b)
    (hw : ∀ u : ℕ, u=p*Mid.left q d*r →
      (200*(b*(u+t))<197*(p*q*r)) ∨
      (200*(b*(2*t))<197*(p*q*r) ∧ 100*(b*(3*u))<197*(p*q*r))) :
    G^k * mult b t < C^k := by
  obtain ⟨v,hv,hu,hm⟩ := hc
  let u := p*Mid.left q d*r
  let z := u/t + 1
  have hz : 0<z := Nat.succ_pos _
  have h₁ : u<z*t ∧ z*t≤u+t := by
    have hl := Nat.mul_div_le u t
    have hu' := Nat.lt_mul_div_succ u (show 0<t by omega)
    rw [mul_add,mul_one] at hu'
    rw [show z*t=t*(u/t)+t by unfold z;ring]
    omega
  have h₂ : b*(z*t)<v := by
    rcases hw u rfl with hh|⟨hh,hh'⟩
    · exact (Nat.mul_le_mul_left b h₁.2).trans_lt (by omega)
    by_cases h : u<2*t
    · have : u/t<2 := (Nat.div_lt_iff_lt_mul (by omega : 0<t)).mpr h
      have hz' : z≤2 := by unfold z;omega
      exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_right t hz')).trans_lt (by omega)
    have hs := Nat.mul_le_mul_left b (show 2*(z*t)≤3*u by omega)
    rw [mul_left_comm b 2] at hs
    omega
  have h₃ := mono_product he hb ht hz (.inl ho) (by rw [mul_assoc];exact h₂.trans hu)
  have h₄ := Nat.mul_le_mul h₃ (increasing.monotone h₁.1.le)
  rw [←mult_eq] at h₄
  apply Nat.lt_of_mul_lt_mul_right (a:=a u)
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left (h₄.trans_lt (increasing h₂)) (pow_pos hg _)).trans_le hm

theorem odd_price {b s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2)
    (ht : 1<t) (hb : 0<b) (ho₁ : ¬2∣b) (hi : (2*B)^k ≤ mult b t)
    (hm : ∀ G C, Bound (2*(p*q*r)) p q r G C → ¬2∣p → Bridge p q r G C s k)
    (hx : 100000*Mid.left q s≤u*q)
    (hw : ∀ v : ℕ, 100000*v≤u*(p*q*r) →
      (200*(b*(v+t))<197*(p*q*r)) ∨
      (200*(b*(2*t))<197*(p*q*r) ∧ 100*(b*(3*v))<197*(p*q*r))) :
    B*common p q r < cost p q r := by
  have ho : ¬2∣p := by have := hp.eq_two_or_odd;omega
  have h₀ := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have hs := odd_link he (common_pos hp.pos q hr.pos)
    (hm _ _ (charge hp hq hr he (by omega) hv) ho) ht hb ho₁ (by
      intro v hv'
      apply hw
      rw [hv']
      convert Nat.mul_le_mul_right r (Nat.mul_le_mul_left p hx) using 1 <;> ring)
  have ha := Nat.mul_le_mul_left (common p q r^k) hi
  by_contra! hc
  have hu := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hc) k
  rw [←mul_assoc 2 B,mul_pow (2*B),mul_comm ((2*B)^k)] at hu
  exact (ha.trans_lt hs).not_ge hu

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.odd_link
#print axioms A211384Short.Odd17.odd_price
