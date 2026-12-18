import A211384Track21TripleCap
import A211384Track21FloorBound

/-!
# An excluded interval of divisors at each semiprime predecessor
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


set_option exponentiation.threshold 3000 in
theorem triple_high_band (he : ¬Decrease N) (hz : 2≤z) (hl : 5007974400≤p*z)
    (hn : 3*(p*z)≤N) (ha : 3*z≤t) (hb : t≤5000000) :
    3*mult p z< mult p t := by
  have hx := ((increasing.monotone hb).trans cap_five_million).trans_lt
    (high_three_far he hn hl)
  have h₀ := Nat.mul_lt_mul_of_pos_right hx (pos _ (by omega : 0<p*z))
  rw [←mult_eq,mul_left_comm] at h₀
  have h₁ := h₀.trans_le (increasing.monotone (Nat.mul_le_mul_left p ha))
  rw [mult_eq p t,mult_eq p z,mul_comm (a t)] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_right h₁
  have hz' := increasing.monotone hz
  rw [show a 2=3 by decide] at hz'
  exact (Nat.mul_le_mul_right _ hz').trans_lt ((mul_comm ..).trans_lt h₂)

theorem First.triple_smooth_bound (h : First p q z) (hz : z.Prime) (hz' : 500≤z)
    (ht : 1<t) (hh : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m) :
    mult p t<2*mult p z := by
  have hn := Nat.le_mul_of_pos_left z h.hq.pos
  have hp := h.hp.pos
  have hm := Nat.pos_of_mul_pos_right (by omega : 0< m*t)
  have h₀ := mono_product h.prior hp ht hm ho
    (by rw [mul_assoc,mul_assoc,hh];exact Nat.mul_lt_mul_of_pos_left (by omega) hp)
  rw [hh] at h₀
  have h₁ := increasing (Nat.mul_lt_mul_of_pos_left (show q*z-1<q*z by omega) hp)
  rw [mult_eq p (q*z-1),mult_eq p (q*z)] at h₁
  have h₂ := A211384GrowthTriple.smooth h.prior h.hq hz hz'
    (by rw [mul_assoc];simpa using Nat.mul_lt_mul_of_pos_right h.hp.one_lt (Nat.mul_pos h.hq.pos hz.pos))
  have h₃ := Nat.mul_le_mul_left (mult p z) (by omega : a (q*z)≤2*a (q*z-1))
  rw [mul_left_comm,←mul_assoc] at h₃
  exact h₀.trans_lt (Nat.lt_of_mul_lt_mul_right
    (h₁.trans_le ((Nat.mul_le_mul_right _ h.hd.le).trans h₃)))

theorem First.triple_band (h : First p q z) (hz : z.Prime) (hz' : 500≤z)
    (hq : 3≤q) (hl : 5007974400≤p*z)
    (ha : 3*z≤t) (hb : t≤5000000) (he : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m) : False := by
  have hn : 3*(p*z)≤p*q*z := by
    rw [←mul_assoc,mul_comm 3 p]
    exact Nat.mul_le_mul_right z (Nat.mul_le_mul_left p hq)
  have h₀ := triple_high_band h.prior hz.two_le hl hn ha hb
  have h₁ := h.triple_smooth_bound hz hz' (by omega) he ho
  omega

theorem First.triple_excluded (h : First p q z) (hz : z.Prime) (hz' : 500≤z)
    (hq : 3≤q) (ho : ¬2∣p) (hl : 5007974400≤p*z)
    (ha : 3*z≤t) (hb : t≤5000000) (he : t∣q*z-1) : False := by
  obtain ⟨m,hm⟩ := he
  exact h.triple_band hz hz' hq hl ha hb ((mul_comm ..).trans hm.symm) (.inl ho)

end A211384Track20
#print axioms A211384Track20.triple_high_band
#print axioms A211384Track20.First.triple_smooth_bound
#print axioms A211384Track20.First.triple_band
#print axioms A211384Track20.First.triple_excluded
