import A211384Bit19Hub

/-!
# Every odd prime power survives in a common column
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem twice_relation (hp : p∈d.primeFactors) (hv : mult 2 d=2) :
    mult p (2*(d/p))*mult 2 (d/p)=2*mult p (d/p) := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ (row_pos hp))
  rw [mul_assoc,←mult_eq,at_row hp (by decide : 0<2),mul_assoc,←mult_eq,
    Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp),mult_eq 2 d,hv]

theorem coprime_retain (hx : 0<x) (hr : r.Prime) (hh : ¬r∣y) (hd : r^i∣x) :
    r^i∣missing x y := by
  have hc := hr.coprime_iff_not_dvd.mpr hh
  exact (hc.pow_left i).dvd_of_dvd_mul_left (hd.trans ((lift_iff hx).mpr (dvd_refl _)))

theorem prescribe (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hr : r.Prime) (ho : r≠2) :
    ∃ q∈d.primeFactors, ¬r∣mult q (d/q) ∧ ¬r∣mult q (2*(d/q)) ∧
    ∀ p∈d.primeFactors, ∀ i : ℕ, 0< i → r^i∣mult p (2*(d/p)) →
      q≠p ∧ r^i∣shared d p q := by
  obtain ⟨q,hq,h₁,h₂⟩ := odd_free hd hv hw hr ho
  refine ⟨q,hq,h₁,h₂,?_⟩
  intro p hp i hi hu
  have hh : ¬r∣2 := fun h => ho ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have ht : r^i∣mult p (d/p) := by
    apply ((hr.coprime_iff_not_dvd.mpr hh).pow_left i).dvd_of_dvd_mul_left
    rw [←twice_relation hp hv]
    exact dvd_mul_of_dvd_left hu _
  have hx := (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨?_,Nat.dvd_gcd (coprime_retain (hx.trans_le (mult_lower (row_pos hp) _)) hr h₁ ht)
    (coprime_retain (hx.trans_le (mult_lower (Nat.mul_pos (by decide : 0<2) (row_pos hp)) _)) hr h₂ hu)⟩
  rintro rfl
  exact h₂ ((dvd_pow_self r hi.ne').trans hu)

theorem union_restriction (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hc : ∀ q∈d.primeFactors, k∣mult q (d/q) ∨ k∣mult q (2*(d/q))) : k∣4 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro r i hr hi
  obtain ⟨q,hq,_,h₁,h₂⟩ := common_row hd hv hw hr
  apply (hr.pow_dvd_iff_le_factorization (by decide : (4:ℕ)≠0)).mpr
  have hx := (Nat.prime_of_mem_primeFactors hq).pos
  rcases hc q hq with he|he
  · have ht := (hr.pow_dvd_iff_le_factorization
      (hx.trans_le (mult_lower (row_pos hq) q)).ne').mp (hi.trans he)
    exact (ht.trans h₁).trans ((Nat.factorization_le_iff_dvd
      (by decide : (2:ℕ)≠0) (by decide : (4:ℕ)≠0)).mpr (by decide) r)
  exact ((hr.pow_dvd_iff_le_factorization (hx.trans_le (mult_lower
    (Nat.mul_pos (by decide : 0<2) (row_pos hq)) q)).ne').mp (hi.trans he)).trans h₂

end A211384Bit19
#print axioms A211384Bit19.twice_relation
#print axioms A211384Bit19.prescribe
#print axioms A211384Bit19.union_restriction
