import A211384SixthPeak

/-!
# ABC with a combined radical

Keep the radical of xz intact so that a shared prime costs only once.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Finset
set_option maxHeartbeats 2300000

theorem combined {x y z : ℕ} {η : ℝ}
    (hη : 0 < η) (hη' : η < 1/2)
    (hx : 0 < x) (hy : 0 < y) (he : x+y=z)
    (ht : (heightThreshold η : ℝ) ≤ L z - L y) :
    (1-η)*L z < L (radical (x*z)) + L y := by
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
  rw [mul_right_comm] at h₅
  have hm := rad_mono (Nat.mul_pos hx hz)
    (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd hgx) (Nat.div_dvd_of_dvd hgz))
  linarith only [h₅,rad_mul (Nat.mul_pos h₁ h₃) h₂,rad_le h₂,
    hm,e₁,e₂,mul_nonneg hη.le hg',congrArg (η * ·) e₂]

theorem combined_shift {U V F G n m : ℕ} (hu : 0<U) (hv : 0<V)
    (hf : 0<F) (hg : 0<G) (hn : 0<n) (hm : 0 < m) :
    radical (U^n*F^m*(V^n*G^m)) = radical (U*V*(F*G)) := by
  rw [show U^n*F^m*(V^n*G^m)=(U*V)^n*(F*G)^m by rw [mul_pow,mul_pow]; ring]
  simp only [radical,Nat.primeFactors_mul (pow_pos (Nat.mul_pos hu hv) n).ne'
    (pow_pos (Nat.mul_pos hf hg) m).ne',
    Nat.primeFactors_mul (Nat.mul_pos hu hv).ne' (Nat.mul_pos hf hg).ne',
    Nat.primeFactors_pow _ hn.ne',Nat.primeFactors_pow _ hm.ne']

theorem combined_loss {U V F G : ℕ} (hu : 0<U) (hv : 0<V)
    (hf : 0<F) (hg : 0<G) :
    L ((U*V).gcd (F*G))+L (radical (U*V*(F*G))) ≤
      L (radical U)+L (radical V)+L F+L G := by
  let S := U*V
  let T := F*G
  have hs := Nat.mul_pos hu hv
  have ht := Nat.mul_pos hf hg
  have hd := Nat.gcd_pos_of_pos_left T hs
  have he : radical (S.gcd T)*radical (S*T)=radical S*radical T :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul S T id
  have h := congrArg L he
  rw [lmul (rad_pos hd) (rad_pos (Nat.mul_pos hs ht)),
    lmul (rad_pos hs) (rad_pos ht)] at h
  have h₀ := loss_mono ht (Nat.gcd_dvd_right S T)
  dsimp [S,T] at h h₀
  rw [lmul hf hg] at h₀
  linarith only [h,h₀,rad_mul hu hv]

end A211384ABC.Twisted
