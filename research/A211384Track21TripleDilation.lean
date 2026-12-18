import A211384Track21TripleLarge

/-!
# Product comparison with a variable lower cofactor
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


theorem scale_variable (hx : 0<x)
    (hp : 6*(p*x+16)≤k) (hz : 2*k*x≤16*z)
    (ha : i*k<p*z+2*k) (hb : y*k<q*x+k)
    (hq : k<q*x) :
    i*y*k≤q*z/3 := by
  have hi' : i*k*x ≤ (p*x+16)*z := by
    have h₁ := Nat.mul_le_mul_right x ha.le
    linarith only [h₁,hz]
  have h₁ := Nat.mul_le_mul (show i*k*x ≤ (p*x+16)*z from hi') (show y*k≤2*(q*x) by omega)
  have h₂ := Nat.mul_le_mul_right (q*z*x) hp
  have h₃ : 3*(i*y*k)≤q*z := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0<k) hx)
    linarith only [h₁,h₂]
  omega

set_option exponentiation.threshold 5000 in
theorem First.transfer_product (h : First p q z) (hp : 5≤p) (hx : 0<x)
    (hs : p*x≤833317) (hq : 25000≤q) (hl : 3*p≤q) (hzx : 625000*x≤z) :
    a (p*z)*a (q*x) ≤ a (q*z) := by
  have hz := h.four_threshold hp (by omega) hq
  have hn := (by decide : 15023923200≤25000*625001).trans (Nat.mul_le_mul hq hz)
  have ht := Nat.mul_le_mul_right (q*z) h.hp.two_le
  have h₁ := Nat.mul_le_mul_right (a (q*z/3)) (cap_five_million.trans
    (high_three_far h.prior (by rw [mul_assoc];omega : 3*(q*z/3)≤p*q*z) (by omega)).le)
  rw [←mult_eq] at h₁
  apply le_trans _ (h₁.trans (increasing.monotone (by omega : 3*(q*z/3)≤q*z)))
  by_cases hb : q*x≤5000000
  · have hy : p*z≤q*z/3 := by
      have := Nat.mul_le_mul_right z hl
      rw [mul_assoc] at this
      omega
    rw [mul_comm (a (p*z))]
    exact Nat.mul_le_mul (increasing.monotone hb) (increasing.monotone hy)
  obtain ⟨i,hi,hi',ha,hb'⟩ := odd_round (by decide : 0<5000000) (p*z)
  obtain ⟨y,hy,hc,hd⟩ := triple_cover (by decide : 0<5000000) (Nat.mul_pos h.hq.pos hx)
  have hh : 6*(p*x+16)≤5000000 := by omega
  have hz' : 2*5000000*x≤16*z := by omega
  have hx' := scale_variable hx hh hz' hb' hd (lt_of_not_ge hb)
  have hu : i*y*5000000<p*q*z := by
    rw [mul_assoc p q]
    exact hx'.trans_lt (by omega)
  rw [mul_comm (a 5000000)]
  exact ((Nat.mul_le_mul (increasing.monotone ha) (increasing.monotone hc)).trans
    (A211384GrowthTriple.super h.prior hi hy (by decide : 1<5000000) (.inl hi') hu)).trans
    (Nat.mul_le_mul_right _ (increasing.monotone hx'))

theorem First.transfer_large_single (h : First p q (r*x)) (hr : r.Prime) (ht : 1<t)
    (he : m*t=q*(r*x)-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hs : ∀ s ∈ (r*x).primeFactors, s≠q → s=r)
    (hp : 5≤p) (hq : 25000≤q) (hl : 3*p≤q)
    (hx : p*x≤833317) (hr' : 625000≤r) :
    mult p t ≤ mult p (q*(r*x)) := by
  have hx' := Nat.pos_of_mul_pos_left (lt_trans Nat.zero_lt_one h.hz)
  have hrx := Nat.le_mul_of_pos_right r hx'
  exact h.transfer_single hr (by omega) ht he ho hs
    ((h.transfer_product hp hx' hx hq hl (Nat.mul_le_mul_right x hr')).trans
      (Nat.le_mul_of_pos_right _ (pos _ hx')))

end A211384Track20
#print axioms A211384Track20.scale_variable
#print axioms A211384Track20.First.transfer_product
#print axioms A211384Track20.First.transfer_large_single
