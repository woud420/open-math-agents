import A211384ShortLowerTerms

/-!
# Exact recovery of the modulus from smaller indices at a drop
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p m j n : ℕ}

theorem lower_divides (hp : p.Prime) (hm : 0 < m) (j : ℕ) :
    a m*lowerTerms p m j ∣ M (p*m) := by
  have hp' := hp.two_le
  have ht : m < p*m := by
    have := Nat.mul_le_mul_right m hp'
    omega
  obtain ⟨k,hk⟩ : a m ∣ M (p*m) :=
    Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,ht⟩)
  rw [hk]
  refine Nat.mul_dvd_mul_left _ ?_
  apply Finset.lcm_dvd
  intro q hq
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2
  have hx := Nat.div_pos (Nat.le_of_dvd hm hd) hq.pos
  have hm' : q*(m/q)=m := Nat.mul_div_cancel' hd
  have hl : m/q < m := by
    have := Nat.mul_le_mul_right (m/q) hq.two_le
    omega
  have hu : a (p*(m/q)) ∣ M (p*m) := Finset.dvd_lcm (f:=a)
    (Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd hd),
      Nat.mul_lt_mul_of_pos_left hl hp.pos⟩)
  rw [hk,mult_eq p (m/q)] at hu
  have hu' : mult p (m/q) ∣ mult q (m/q)*k := by
    apply Nat.dvd_of_mul_dvd_mul_right (pos _ hx)
    rwa [mul_right_comm,←mult_eq q (m/q),hm']
  have hy := hp.pos.trans_le (mult_lower hx p)
  have hh := (lift_iff hy).mp hu'
  exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans hh

theorem lower_low (hp : p.Prime) (hd : 8 ≤ p*m) (hv : mult 2 (p*m)=2)
    (ha : a (p*m)=M (p*m) ∨ a (p*m)=2*M (p*m)) (j : ℕ) :
    M (p*m)=a m*lowerTerms p m j := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  apply Nat.dvd_antisymm _ (lower_divides hp hm j)
  have hc := lower_cut hp hm j
  have hb := lower_pos hp hm j
  rcases ha with ha|ha
  · exact (hc.weaken hp (by decide) (by decide : 2*1 ∣ 2*2)).bound hp hm (by omega)
      (by decide) hb (by simpa using ha) hv
  exact hc.bound hp hm (by omega) (by decide) hb ha hv

theorem lower_exact (hp : p.Prime) (hd : 8 ≤ p*m) (hv : mult 2 (p*m)=2)
    (hw : 2 < mult 2 (p*m-1)) (j : ℕ) :
    M (p*m)=a m*lowerTerms p m j := lower_low hp hd hv (drop_two hd hv hw).2.1 j

theorem exceptional_exact (hp : p.Prime) (hd : 8 ≤ p*m) (hv : mult 2 (p*m)=2)
    (ha : a (p*m)=2*a (p*m-1)+1) (j : ℕ) :
    mult p m = lowerTerms p m j := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  have hr : a (p*m) = M (p*m) := by
    rcases low_multiplier (n:=p*m) (by omega) (by omega) with h|h <;> omega
  apply Nat.eq_of_mul_eq_mul_right (pos m hm)
  rw [←mult_eq p,hr,lower_low hp hd hv (.inl hr) j,mul_comm]

theorem exceptional_descent (hp : p.Prime) (hd : 8 ≤ p*m) (hv : mult 2 (p*m)=2)
    (ha : a (p*m)=2*a (p*m-1)+1)
    (hl : lowerTerms p m j ≤ 2*p^2 ∨ lowerTerms p m j ≠ lowerTerms p m 0) :
    Earlier (2*(p*m)) := by
  by_contra he
  have hl₀ := exceptional_exact hp hd hv ha 0
  have hlj := exceptional_exact hp hd hv ha j
  have hs := every_prime hp (by omega) hv he
  omega

theorem loss_descent (hp : p.Prime) (hd : 8 ≤ p*m) (hv : mult 2 (p*m)=2)
    (hw : 2 < mult 2 (p*m-1)) (hx : lowerTerms p m j ≠ lowerTerms p m 0) :
    False := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  exact hx (Nat.eq_of_mul_eq_mul_left (pos _ hm)
    ((lower_exact hp hd hv hw j).symm.trans (lower_exact hp hd hv hw 0)))

end A211384Short
#print axioms A211384Short.lower_divides
#print axioms A211384Short.lower_low
#print axioms A211384Short.exceptional_exact
#print axioms A211384Short.exceptional_descent
#print axioms A211384Short.lower_exact
#print axioms A211384Short.loss_descent
