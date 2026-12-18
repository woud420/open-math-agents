import A211384Track21TripleAdvance

/-!
# A lower bound independent of the first odd prime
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


theorem First.power_top (h : First p q (q^i)) : TopBase p q (q^i) := by
  refine ⟨h,?_⟩
  intro r t hr he
  rw [mul_assoc,mul_assoc] at he
  have ht := Nat.eq_of_mul_eq_mul_left h.hp.pos he
  have hd : r∣q*q^i := by rw [←ht];exact dvd_mul_right ..
  rw [←pow_succ'] at hd
  rw [(Nat.prime_dvd_prime_iff_eq hr.hq h.hq).mp (hr.hq.dvd_of_dvd_pow hd)] at ht
  exact (Nat.eq_of_mul_eq_mul_left h.hq.pos ht).le

theorem First.double_top (h : First p q q) : TopBase p q q := by
  have h₀ : First p q (q^1) := by rwa [pow_one]
  simpa using h₀.power_top

theorem First.power_one (h : First p q q)
    (ht : 1<t) (he : m*t=q*q-1) (ho : ¬2∣p ∨ ¬2∣m) :
    mult p t < mult p q := by
  have h₀ : First p q (q^1) := by rwa [pow_one]
  simpa using (h₀.transfer_power ht (by simpa using he : m*t=q*q^1-1) ho).1

theorem First.double_divisor (h : First p q q)
    (ht : 1<t) (he : t∣q*q-1) (ho : ¬2∣p) :
    mult p t < mult p q := by
  obtain ⟨m,hm⟩ := he
  exact h.power_one ht ((mul_comm ..).trans hm.symm) (.inl ho)

theorem First.double_five (h : First p q q) (hp : 5≤p) (hq : p≤q) : 1250000<q := by
  have hl := h.five_floor hp hq
  have hz := h.four_threshold hp hq (by omega)
  have hq' := h.hq.eq_two_or_odd
  have hp' := h.hp.eq_two_or_odd
  have hn : 4*(p*q)<p*q*q := by
    rw [mul_comm 4]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos h.hp.pos h.hq.pos)
  have ht := (by decide : 3125000≤5*625000).trans (Nat.mul_le_mul hp hz.le)
  by_contra! hu
  have hh : q<1250000 := by omega
  have he : q*q-1=(q-1)*(q+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  rcases (show 4∣q+1 ∨ 4∣q-1 by omega) with hd|hd
  · have hd' : 4*(q-1)∣q*q-1 := by rw [he,mul_comm 4];exact Nat.mul_dvd_mul_left _ hd
    exact (h.double_divisor (by omega) hd' (by omega)).not_ge
      (shifted_compare h.prior hn ht (by omega) hh le_rfl (by omega)).le
  have hd' : 4*(q+1)∣q*q-1 := by rw [he];exact Nat.mul_dvd_mul_right hd _
  exact (h.double_divisor (by omega) hd' (by omega)).not_ge
    (shifted_compare h.prior hn ht (by omega) hh (by omega) le_rfl).le

theorem First.double_odd (h : First p q q) (hp : 3≤p) (hq : p≤q) : 1250000<q := by
  by_cases he : p=3
  · subst p
    have hq₀ := h.double_top.ternary_floor
    exact h.ternary_threshold ((by decide : 5007974400≤120890*120890).trans (Nat.mul_le_mul hq₀ hq₀))
  exact h.double_five (by have := h.hp.eq_two_or_odd;omega) hq

end A211384Track20
#print axioms A211384Track20.First.power_top
#print axioms A211384Track20.First.double_top
#print axioms A211384Track20.First.power_one
#print axioms A211384Track20.First.double_divisor
#print axioms A211384Track20.First.double_five
#print axioms A211384Track20.First.double_odd
