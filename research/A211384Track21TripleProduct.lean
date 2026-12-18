import A211384Track21TripleCap

/-!
# Product comparison up to the enlarged range of odd primes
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


theorem cap_25000 : a 25000≤2^220 := by
  rw [←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem First.triple_small (h : First p q z) (hq : q≤25000) (hl : 3*p≤q) :
    a (p*z)*a q ≤ a (q*z) := by
  have hp := h.hp.pos
  have hn := h.far (by omega)
  have ht := Nat.mul_le_mul_right (q*z) h.hp.two_le
  have h₀ := (increasing.monotone hq).trans cap_25000
  have hx : p*z≤q*z/3 := by
    have := Nat.mul_le_mul_right z hl
    rw [mul_assoc] at this
    omega
  have h₁ := high_ternary h.prior (by omega : 150000≤q*z/3)
    (by rw [mul_assoc];omega)
  rw [mul_comm (a (p*z))]
  exact (Nat.mul_le_mul (h₀.trans h₁) (increasing.monotone hx)).trans
    (by rw [←mult_eq];exact increasing.monotone (by omega))

theorem triple_round (hp : 6*(p+16)≤k) (hz : 2*k≤16*z)
    (ha : i*k<p*z+2*k) (hb : y*k<q+k)
    (hq : k<q) :
    i*y*k≤q*z/3 := by
  have hi : i*k≤(p+16)*z := by rw [add_mul];omega
  have hj : y*k≤2*q := by omega
  have h₁ := Nat.mul_le_mul hi hj
  have h₂ := Nat.mul_le_mul_right (q*z) hp
  have h₃ : 3*(i*y*k)≤q*z := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<k by omega)
    linarith only [h₁,h₂]
  omega

theorem triple_cover (hk : 0<k) (hq : 0<q) :
    ∃ y, 0<y ∧ q≤y*k ∧ y*k<q+k := by
  refine ⟨(q-1)/k+1,Nat.succ_pos _,?_⟩
  have h₁ := Nat.div_add_mod (q-1) k
  have h₂ := Nat.mod_lt (q-1) hk
  rw [Nat.succ_mul,mul_comm _ k]
  omega

set_option exponentiation.threshold 5000 in
theorem First.triple_large (h : First p q z) (hp : 5≤p)
    (hs : p≤833317) (hq : 25000≤q) (hl : 3*p≤q) :
    a (p*z)*a q ≤ a (q*z) := by
  have hz := h.four_threshold hp (by omega) hq
  have hn := (by decide : 15023923200≤25000*625001).trans (Nat.mul_le_mul hq hz)
  have ht := Nat.mul_le_mul_right (q*z) h.hp.two_le
  have h₁ := Nat.mul_le_mul_right (a (q*z/3)) (cap_five_million.trans
    (high_three_far h.prior (by rw [mul_assoc];omega : 3*(q*z/3)≤p*q*z) (by omega)).le)
  rw [←mult_eq] at h₁
  apply le_trans _ (h₁.trans (increasing.monotone (by omega : 3*(q*z/3)≤q*z)))
  by_cases hb : q≤5000000
  · have hx : p*z≤q*z/3 := by
      have := Nat.mul_le_mul_right z hl
      rw [mul_assoc] at this
      omega
    rw [mul_comm (a (p*z))]
    exact Nat.mul_le_mul (increasing.monotone hb) (increasing.monotone hx)
  obtain ⟨i,hi,hi',ha,hb'⟩ := odd_round (by decide : 0<5000000) (p*z)
  obtain ⟨y,hy,hc,hd⟩ := triple_cover (by decide : 0<5000000) h.hq.pos
  have hh : 6*(p+16)≤5000000 := by omega
  have hz' : 2*5000000≤16*z := by omega
  have hx := triple_round hh hz' hb' hd (lt_of_not_ge hb)
  have hu : i*y*5000000<p*q*z := by
    rw [mul_assoc p q]
    exact hx.trans_lt (by omega)
  rw [mul_comm (a 5000000)]
  exact ((Nat.mul_le_mul (increasing.monotone ha) (increasing.monotone hc)).trans
    (A211384GrowthTriple.super h.prior hi hy (by decide : 1<5000000) (.inl hi') hu)).trans
    (Nat.mul_le_mul_right _ (increasing.monotone hx))

theorem First.triple_product (h : First p q z) (hs : p≤833317) (hl : 3*p≤q) :
    a (p*z)*a q ≤ a (q*z) := by
  by_cases hp : p≤944
  · exact h.three_product hp (by have := h.hp.pos;omega)
  rcases le_total q 25000 with hh|hh
  · exact h.triple_small hh hl
  exact h.triple_large (by omega) hs hh hl

theorem First.triple_before (h : First p q z) (hz : z.Prime) (hs : p≤833317) (hl : 3*p≤q) :
    mult p (q*z-1)≤ mult p (q*z) :=
  h.before_cost hz (h.triple_product hs hl)

end A211384Track20
#print axioms A211384Track20.cap_25000
#print axioms A211384Track20.First.triple_small
#print axioms A211384Track20.triple_round
#print axioms A211384Track20.triple_cover
#print axioms A211384Track20.First.triple_large
#print axioms A211384Track20.First.triple_product
#print axioms A211384Track20.First.triple_before
