import A211384Track20BlockFactor

/-!
# A small exact gcd at every exponent coprime to the remainder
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
variable {e : ℕ}

theorem coprime_factor (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (ha : a p=r^e)
    (hc : (k%e).Coprime k) :
    (mult (p+1) (p-1)).gcd (a (2*d))=(r+1).gcd (k/e) := by
  have h₀ := full_factor hu hp hi hr hs ha
  have h₁ : (k%e).gcd (e*(k/e))=1 := by
    have h₂ : (k%e).gcd (e*(k/e)+k%e)=(k%e).gcd (e*(k/e)) := Nat.gcd_add_self_right ..
    rw [Nat.div_add_mod] at h₂
    exact h₂.symm.trans hc.gcd_eq_one
  simpa [h₁] using h₀

theorem prime_factor (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (ha : a p=r^e) (hk : k.Prime) :
    (mult (p+1) (p-1)).gcd (a (2*d))=(r+1).gcd (k/e) ∧
    (mult 2 (d-1)).gcd (mult 2 d)∣(r+1).gcd (k/e) := by
  obtain ⟨he,ho,he',hk',_⟩ := common_test hu hp hi hr hs ha
    (one_dvd _) (one_dvd _)
  have h₀ := Nat.mod_lt k he
  have h₁ : k%e%2=1 := (Nat.mod_mod_of_dvd k ho).trans hk'
  have hc : (k%e).Coprime k := (hk.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega)).symm
  have h₂ := coprime_factor hu hp hi hr hs ha hc
  refine ⟨h₂,?_⟩
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have hp₀ : 3≤p := by
    by_contra! hh
    have := Nat.pow_le_pow_left (show p≤2 by omega) 2
    omega
  have h₃ : mult 2 (d-1)∣mult (p+1) (p-1) := by
    apply (Nat.mul_dvd_mul_iff_right (pos _ (by omega : 0<p-1))).mp
    rw [←mult_eq,show (p+1)*(p-1)=p^2-1 by simpa using (Nat.pow_two_sub_pow_two p 1).symm,
      show p^2-1=2*(d-1) by omega,mult_eq]
    exact Nat.mul_dvd_mul_left _ (term_dvd (shifted_half hp hp₀ hi).1)
  rw [←h₂]
  apply Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans h₃)
  rw [mult_eq 2 d]
  exact (Nat.gcd_dvd_right ..).trans (dvd_mul_right ..)

end A211384Track20
#print axioms A211384Track20.coprime_factor
#print axioms A211384Track20.prime_factor
