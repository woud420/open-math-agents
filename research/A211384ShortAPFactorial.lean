import A211384TenthMass
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.ZMod.Basic

/-!
# A factorial in the product of equally spaced numbers
-/
noncomputable section
namespace A211384Short
open Finset Real
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

/-- Multiplication by the step to the power of the length supplies all missing
prime factors of the factorial. Other prime powers see a block of consecutive
integers after rescaling by an inverse. -/
theorem ap_factorial (K n b : ℕ) :
    n.factorial ∣ K^n * ∏ i ∈ range n, (K*(b+i)+1) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases h : p∣K
  · have h₁ := (hp.pow_dvd_iff_le_factorization n.factorial_ne_zero).mp hk
    have h₂ := Nat.factorization_factorial_le_div_pred hp n
    have h₃ := Nat.div_le_self n (p-1)
    exact dvd_mul_of_dvd_left ((pow_dvd_pow p (by omega : k≤n)).trans (pow_dvd_pow_of_dvd h n)) _
  have hc : K.Coprime (p^k) := ((hp.coprime_iff_not_dvd.mpr h).symm).pow_right _
  let v := ((K : ZMod (p^k))⁻¹).val
  have hv : K*v ≡ 1 [MOD p^k] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one]
    exact ZMod.mul_val_inv hc
  have hr : (∏ i ∈ range n, K*(b+v+i)) ≡
      (∏ i ∈ range n, (K*(b+i)+1)) [MOD p^k] := by
    apply Nat.ModEq.prod
    intro i _
    rw [show b+v+i=b+i+v by omega,mul_add]
    exact hv.add_left _
  apply dvd_mul_of_dvd_right
  apply (hr.dvd_iff (dvd_refl _)).mp
  rw [prod_mul_distrib,←Nat.ascFactorial_eq_prod_range]
  exact dvd_mul_of_dvd_right (hk.trans ((b+v).factorial_dvd_ascFactorial n)) _

end A211384Short
#print axioms A211384Short.ap_factorial
