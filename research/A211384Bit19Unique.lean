import A211384Bit19Small

/-!
# The iterated test has a single exceptional prime pair
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem only_pair (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (hi : 0< i) (ho : 4^i*p≤q)
    (h : Four)
    (hb : mult q (d/q)*mult 2 (d/p) ≤ 28^i*(mult p (d/p)*mult 2 (d/q))) :
    d=39 ∧ p=3 ∧ q=13 := by
  have h₀ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have h₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
  have h₂ : 4^i*(d/q)≤d/p := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.prime_of_mem_primeFactors hp).pos
    rw [h₀,mul_left_comm,←mul_assoc]
    exact (Nat.mul_le_mul_right _ ho).trans_eq h₁
  have hh : mult p (d/p)*a (d/p)=mult q (d/q)*a (d/q) := by
    rw [←mult_eq,←mult_eq,h₀,h₁]
  have hx := (Nat.prime_of_mem_primeFactors hp).pos.trans_le (mult_lower (row_pos hp) p)
  have hp₀ := (Nat.prime_of_mem_primeFactors hp).two_le
  have h₄ := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤ i from hi)
  have h₅ := (Nat.mul_le_mul_right p h₄).trans ho
  obtain ⟨hp',hp₁,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq',hq₁,_⟩ := Nat.mem_primeFactors.mp hq
  have h₇ := ((Nat.coprime_primes hp' hq').mpr (by omega)).mul_dvd_of_dvd_of_dvd hp₁ hq₁
  rw [mul_comm] at h₇
  have h₈ := Nat.le_of_dvd (row_pos hq) ((Nat.dvd_div_iff_mul_dvd hq₁).mpr h₇)
  by_contra hbad
  have hs : 5≤d/q ∨ 5*(d/q)<d/p ∨ 2≤ i := by
    have hc : p∣d/q := (Nat.dvd_div_iff_mul_dvd hq₁).mpr h₇
    by_contra! hh'
    have ht : q≤5*p := by
      apply Nat.le_of_mul_le_mul_right _ (row_pos hq)
      rw [h₁,mul_assoc,mul_left_comm 5]
      exact h₀.symm.trans_le (Nat.mul_le_mul_left _ hh'.2.1)
    have hn : 4*p≤q := by omega
    have hf : ∀ u v : Fin 21, u.val.Prime → v.val.Prime → u.val≤4 →
        4*u.val≤v.val → v.val≤5*u.val → u.val=3 ∧ v.val=13 := by decide +kernel
    obtain ⟨hu,hv⟩ := hf ⟨p,by omega⟩ ⟨q,by omega⟩ hp' hq' (show p≤4 by omega) hn ht
    change p=3 at hu
    change q=13 at hv
    rw [hu] at hc
    rw [hv] at h₁
    have heq : d/q=3 := by omega
    rw [hv] at heq
    rw [heq] at h₁
    exact hbad ⟨by omega,hu,hv⟩
  have h₃ := all_scales h (hp₀.trans h₈) h₂ hi hs
  exfalso
  rw [mult_eq 2 (d/q),mult_eq 2 (d/p)] at h₃
  apply hb.not_gt
  apply Nat.lt_of_mul_lt_mul_right (a:=a (d/q))
  calc
    _ = mult p (d/p)*(28^i*(mult 2 (d/q)*a (d/q))) := by ring
    _ < mult p (d/p)*(mult 2 (d/p)*a (d/p)) := Nat.mul_lt_mul_of_pos_left h₃ hx
    _ = mult 2 (d/p)*(mult p (d/p)*a (d/p)) := by rw [mul_left_comm]
    _ = _ := by rw [hh]; ring



theorem fires39 : Fires 39 3 13 := by
  right
  exact ⟨1,by decide,by decide,by decide +kernel⟩

end A211384Bit19
#print axioms A211384Bit19.only_pair
#print axioms A211384Bit19.fires39
