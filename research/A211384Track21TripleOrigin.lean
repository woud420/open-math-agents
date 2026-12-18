import A211384Track21TripleTransfer
import A211384DropCarry

/-!
# A predecessor obstruction must have a particular earlier source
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


theorem First.transfer_factor (h : First p q z) (hz : 3≤z) (ht : 1<t)
    (he : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hw : mult p z ≤ mult p t) :
    ∃ r ∈ z.primeFactors, r≠q ∧ ¬a (q*(z/r))∣a z*mult q (p*z) := by
  by_contra! hf
  apply (h.transfer_loss hz ht he ho hw).2.2
  apply Nat.dvd_of_mul_dvd_mul_right (pos _ (by omega : 0<z))
  rw [pitch_eq h.hq.one_lt hz,mul_comm _ (a z)]
  apply A211384Drop.from_cofactors (Nat.mul_pos h.hq.pos (by omega : 0<z))
  intro r hr
  by_cases hq : r=q
  · subst r
    rw [Nat.mul_div_cancel_left _ h.hq.pos]
    exact dvd_mul_right ..
  obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have h₀ := (hr.dvd_mul.mp hd).resolve_left
    (fun hh => hq ((Nat.prime_dvd_prime_iff_eq hr h.hq).mp hh))
  rw [Nat.mul_div_assoc q h₀]
  exact hf r (Nat.mem_primeFactors.mpr ⟨hr,h₀,by omega⟩) hq

theorem First.transfer_reduced (h : First p q z)
    (hr : r ∈ z.primeFactors) (hf : ¬a (q*(z/r))∣a z*mult q (p*z)) :
    ¬ (missing (mult q (z/r)) (mult r (z/r))).gcd (mult p z) ∣ upperG p q z := by
  have hz : 0<z := lt_trans Nat.zero_lt_one h.hz
  have hv := Nat.dvd_of_mem_primeFactors hr
  have hx := Nat.div_pos (Nat.le_of_dvd hz hv) (Nat.prime_of_mem_primeFactors hr).pos
  let D := missing (mult q (z/r)) (mult r (z/r))
  have hd (k : ℕ) : a (q*(z/r))∣a z*k ↔ D∣k := by
    have hh : a z=mult r (z/r)*a (z/r) := by rw [←mult_eq,Nat.mul_div_cancel' hv]
    rw [hh,mult_eq,mul_right_comm (mult r ..),Nat.mul_dvd_mul_iff_right (pos _ hx)]
    exact lift_iff (h.hq.pos.trans_le (mult_lower hx _))
  have h₀ : D∣mult q z := (hd _).mp (by
    rw [mul_comm (a z),←mult_eq]
    exact term_dvd (Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd hv)))
  intro hh
  apply hf
  apply (hd _).mpr
  apply Nat.dvd_of_mul_dvd_mul_left (pair_gcd_pos h.hp.pos h.hq.pos hz)
  have h₁ := Nat.lcm_dvd h₀ (show factorG p q z∣mult q z from Nat.gcd_dvd_right ..)
  have h₂ := Nat.mul_dvd_mul (show D.gcd (factorG p q z)∣upperG p q z from
    dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_left ..)
      ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..))) hh) h₁
  rwa [Nat.gcd_mul_lcm,h.transfer_upper,mul_comm D] at h₂

theorem First.transfer_origin (h : First p q z) (hz : 3≤z) (ht : 1<t)
    (he : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m)
    (hw : mult p z ≤ mult p t) :
    ∃ r ∈ z.primeFactors, r≠q ∧
    ¬ (missing (mult q (z/r)) (mult r (z/r))).gcd (mult p z) ∣ upperG p q z := by
  obtain ⟨r,hr,hn,hf⟩ := h.transfer_factor hz ht he ho hw
  exact ⟨r,hr,hn,h.transfer_reduced hr hf⟩

end A211384Track20
#print axioms A211384Track20.First.transfer_factor
#print axioms A211384Track20.First.transfer_reduced
#print axioms A211384Track20.First.transfer_origin
