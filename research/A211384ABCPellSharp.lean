import A211384ABCPellTransfer

/-!
# A sharper effective abc estimate with a single small additive term

When U F² + N = G² is divided by g = gcd(U F²,N), keep N/g in
the radical estimate. The loss from scaling down the height cancels
against the saving on N/g. This avoids charging N twice.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 70000

theorem abc_small_term {A B C M V k : ℕ} {η : ℝ}
    (hη : 0<η) (hη' : η<1/2) (ha : 0<A) (hb : 0<B) (hm : 0<M) (hv : 0<V)
    (he : A+B=C) (hf : A*C ∣ M*V^k)
    (ht : (heightThreshold η : ℝ) ≤ L C - L B) :
    (1-η)*L C < L (radical V) + L M + L B := by
  let g := A.gcd B
  have hg₀ : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hc : 0 < C := by omega
  have ha' : g ∣ A := Nat.gcd_dvd_left ..
  have hb' : g ∣ B := Nat.gcd_dvd_right ..
  have hc' : g ∣ C := by rw [← he]; exact dvd_add ha' hb'
  have h₁ : 0 < A/g := Nat.div_pos (Nat.le_of_dvd ha ha') hg₀
  have h₂ : 0 < B/g := Nat.div_pos (Nat.le_of_dvd hb hb') hg₀
  have h₃ : 0 < C/g := Nat.div_pos (Nat.le_of_dvd hc hc') hg₀
  have h₄ : A/g + B/g = C/g := by
    apply Nat.eq_of_mul_eq_mul_left hg₀
    rw [mul_add,Nat.mul_div_cancel' ha',Nat.mul_div_cancel' hb',Nat.mul_div_cancel' hc',he]
  have h₅ := lmul hg₀ h₃
  have h₆ := lmul hg₀ h₂
  rw [Nat.mul_div_cancel' hc'] at h₅
  rw [Nat.mul_div_cancel' hb'] at h₆
  have ht' : (heightThreshold η : ℝ) ≤ L (C/g) - L 1 := by
    rw [show L 1=0 by simp [L]]
    linarith only [h₅,ht,lmono hg₀ (Nat.le_of_dvd hb hb')]
  have hd : A/g*(B/g)*(C/g) ∣ M*V^k*(B/g) := by
    rw [mul_right_comm]
    exact Nat.mul_dvd_mul ((Nat.mul_dvd_mul (Nat.div_dvd_of_dvd ha')
      (Nat.div_dvd_of_dvd hc')).trans hf) dvd_rfl
  have hcop : (A/g).gcd (B/g) = 1 := Nat.coprime_div_gcd_div_gcd hg₀
  have h := abc_cubic hη hη' h₁ h₂ hv hm h₂ h₄ hcop.le hd ht'
  rw [show L 1=0 by simp [L]] at h
  have hg : 0 ≤ L g := by simpa [L] using lmono (by decide : 0<1) hg₀
  rw [h₅,h₆]
  linarith only [h,mul_nonneg hη.le hg]

theorem pell_sharp_log {U N F G P : ℕ}
    (hu : 0<U) (hn : 0<N) (hf : 0<F) (hg : 0<G)
    (he : U*F^2+N = G^2) (hu' : U ≤ P^2) (hn' : N^10 ≤ P^21)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L (G^2)-L N) :
    996*L F < 1000*L (mass F 1 1) + 6204*L P := by
  have h₀ := abc_small_term (by norm_num : (0:ℝ)<1/1000) (by norm_num)
    (Nat.mul_pos hu (pow_pos hf 2)) hn hu (Nat.mul_pos hf hg) he (k:=2) (dvd_of_eq (by ring)) ht
  have h₁ := lmono (Nat.mul_pos hu (pow_pos hf 2)) (show U*F^2 ≤ G^2 by omega)
  have h₂ := lmono hu hu'
  have h₃ := lmono (pow_pos hn 10) hn'
  rw [lmul hu (pow_pos hf _),lpow,lpow] at h₁
  rw [lpow] at h₀ h₂
  rw [lpow,lpow] at h₃
  have h₄ := mass_estimate (A:=F) (B:=1) (X:=1) (Y:=1) hf (by decide) (by simp) 1
  rw [gain,mul_one,mul_one,show L (radical 1)=0 by simp [radical,L]] at h₄
  norm_num at h₀ h₁ h₂ h₃ h₄
  linarith only [h₀,h₁,h₂,h₃,h₄,rad_mul hf hg,rad_le hg]

theorem pell_tight {X Y H A B F J D U G N P : ℕ}
    (hx : X=Y+1) (hy : 0<Y)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (hf : 0<F) (hj : 0<J) (hd : 0<D)
    (he : D*(X*H+1)=F*J) (hfj : (F.gcd J)^10 ≤ P^21)
    (hd' : D^10≤P) (hh' : (H+1)^10≤P)
    (hu : 0<U) (hn : 0<N) (hg : 0<G)
    (hpell : U*F^2+N = G^2) (hu' : U ≤ P^2) (hn' : N^10 ≤ P^21)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L (G^2)-L N) :
    F^996 < mass (A*B) (X*Y) 1 ^ 1000 * P^8504 := by
  have hp : 0<P := (pow_pos hd 10).trans_le hd'
  have h₀ := pell_sharp_log hu hn hf hg hpell hu' hn' ht
  have h₁ := transfer_mass hf hj (by decide : 0 < 1) hd (Nat.succ_pos (X*H))
    (j:=0) (by simpa using he) 1
  rw [one_mul] at h₁
  have h₂ := h₁.trans (Nat.mul_dvd_mul (mass_v_sharp hx hy rfl ha hb 1) dvd_rfl)
  have h₃ := lmono (mass_pos ..) (Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (mass_pos ..) (Nat.succ_pos H))
      (Nat.mul_pos hd (Nat.gcd_pos_of_pos_left J hf))) h₂)
  rw [lmul (Nat.mul_pos (mass_pos ..) (Nat.succ_pos H)) (Nat.mul_pos hd (Nat.gcd_pos_of_pos_left J hf)),
    lmul (mass_pos ..) (Nat.succ_pos H),lmul hd (Nat.gcd_pos_of_pos_left J hf)] at h₃
  have h₄ := lmono (pow_pos (Nat.gcd_pos_of_pos_left J hf) 10) hfj
  have h₅ := lmono (pow_pos hd 10) hd'
  have h₆ := lmono (pow_pos (Nat.succ_pos H) 10) hh'
  rw [lpow,lpow] at h₄
  rw [lpow] at h₅ h₆
  by_contra! hh
  have h₇ := lmono (Nat.mul_pos (pow_pos (mass_pos ..) 1000) (pow_pos hp 8504)) hh
  rw [lmul (pow_pos (mass_pos ..) _) (pow_pos hp _),lpow,lpow,lpow] at h₇
  norm_num at h₄ h₅ h₆ h₇
  linarith only [h₀,h₃,h₄,h₅,h₆,h₇]

end A211384ABC

#print axioms A211384ABC.pell_tight
