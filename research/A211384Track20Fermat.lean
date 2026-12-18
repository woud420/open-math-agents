import A211384Track20ExactTwo

/-!
# Every factor outside the base plus one is one modulo a prime exponent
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
theorem prime_period (hk : k.Prime) (hk' : k%2=1) (hr : 0<r)
    (hq : q.Prime) (hd : q∣r^k+1) (hh : ¬q∣r+1) : k∣q-1 := by
  have h₀ : ¬q∣r := fun h => hq.not_dvd_one
    ((Nat.dvd_add_right (dvd_pow h hk.ne_zero)).mp hd)
  have h₁ := Nat.ModEq.pow_card_sub_one_eq_one hq
    (hq.coprime_iff_not_dvd.mpr h₀).symm
  have h₂ := (Nat.modEq_iff_dvd' (Nat.pow_pos hr : 1≤r^(q-1))).mp h₁.symm
  have h₃ := h₂.trans (Nat.pow_sub_one_dvd_pow_sub_one r (dvd_mul_left (q-1) 2))
  have h₄ := minus_plus hr hk' h₃ hd
  have h₅ := (Nat.dvd_prime hk).mp (Nat.gcd_dvd_right (q-1) k)
  rcases h₅ with h|h
  · rw [h,pow_one] at h₄
    exact (hh h₄).elim
  exact h ▸ Nat.gcd_dvd_left (q-1) k

theorem divisor_period (hk : k.Prime) (hk' : k%2=1) (hr : 0<r)
    (hd : x∣r^k+1) (hc : x.Coprime (r+1)) : x ≡ 1 [MOD k] := by
  induction x using Nat.recOnMul with
  | zero => simp at hd
  | one => rfl
  | prime q hq =>
    have ht := prime_period hk hk' hr hq hd (hq.coprime_iff_not_dvd.mp hc)
    exact ((Nat.modEq_iff_dvd' hq.pos).mpr ht).symm
  | mul u v hu hv =>
    have h₁ := hu ((dvd_mul_right ..).trans hd) (hc.of_dvd_left (dvd_mul_right ..))
    have h₂ := hv ((dvd_mul_left ..).trans hd) (hc.of_dvd_left (dvd_mul_left ..))
    simpa using h₁.mul h₂

end A211384Track20
#print axioms A211384Track20.prime_period
#print axioms A211384Track20.divisor_period
