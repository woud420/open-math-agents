import A211384ABCResidual

/-!
# An additive estimate without a coprimality hypothesis

Normalizing by the gcd reduces the height, but saves at least as
much when one uses the full size of the difference in the bound.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Finset

set_option maxHeartbeats 1400000

theorem rad_mono {x y : ℕ} (hy : 0 < y) (hd : x ∣ y) :
    L (radical x) ≤ L (radical y) := by
  have hx := Nat.pos_of_dvd_of_pos hd hy
  exact lmono (rad_pos hx) (Nat.le_of_dvd (rad_pos hy)
    (prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono hd hy.ne')))

theorem difference {x y z : ℕ} {η : ℝ}
    (hη : 0 < η) (hη' : η < 1/2)
    (hx : 0 < x) (hy : 0 < y) (he : x+y=z)
    (ht : (heightThreshold η : ℝ) ≤ L z - L y) :
    (1-η)*L z < L (radical x) + L (radical z) + L y := by
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hz : 0 < z := by omega
  have hgx : g ∣ x := Nat.gcd_dvd_left ..
  have hgy : g ∣ y := Nat.gcd_dvd_right ..
  have hgz : g ∣ z := he ▸ dvd_add hgx hgy
  have h₁ : 0 < x/g := Nat.div_pos (Nat.le_of_dvd hx hgx) hg
  have h₂ : 0 < y/g := Nat.div_pos (Nat.le_of_dvd hy hgy) hg
  have h₃ : 0 < z/g := Nat.div_pos (Nat.le_of_dvd hz hgz) hg
  have h₄ : x/g + y/g = z/g := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [mul_add,Nat.mul_div_cancel' hgx,Nat.mul_div_cancel' hgy,Nat.mul_div_cancel' hgz,he]
  have e₁ := lmul hg h₂
  have e₂ := lmul hg h₃
  rw [Nat.mul_div_cancel' hgy] at e₁
  rw [Nat.mul_div_cancel' hgz] at e₂
  have ht' : (heightThreshold η : ℝ) ≤ L (z/g) := by
    linarith only [ht,e₂,lmono hg (Nat.le_of_dvd hy hgy)]
  have h₅ := log_radical_bound η hη hη' (x/g) (y/g) (z/g)
    h₁ h₂ h₄ (Nat.coprime_div_gcd_div_gcd hg) ht'
  change (1-η)*L (z/g) < L (radical (x/g*(y/g)*(z/g))) at h₅
  have hg' : 0 ≤ L g := Real.log_nonneg (by exact_mod_cast hg)
  linarith only [h₅,rad_mul (Nat.mul_pos h₁ h₂) h₃,rad_mul h₁ h₂,rad_le h₂,
    rad_mono hx (Nat.div_dvd_of_dvd hgx),rad_mono hz (Nat.div_dvd_of_dvd hgz),e₁,e₂,
    mul_nonneg hη.le hg',congrArg (η * ·) e₂]

end A211384ABC
