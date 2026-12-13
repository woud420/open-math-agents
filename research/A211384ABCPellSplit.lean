import A211384ABCPellSharp

/-!
# Cancellation of a common coefficient in a Pell equation

In U F² + N = G², first divide out a common divisor w of U,N.
The resulting height loss cancels against N/w, while the coefficient
in the radical drops from U to U/w. Use P² ≤ 2U as well, keeping
the coefficient on the height side of the abc estimate.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2200000
set_option exponentiation.threshold 70000

theorem pell_cancel {U N F G w : ℕ} {η : ℝ}
    (hη : 0<η) (hη' : η<1/2) (hu : 0<U) (hn : 0<N) (hf : 0<F) (hg : 0<G)
    (he : U*F^2+N = G^2) (hw : 0<w) (hwu : w ∣ U) (hwn : w ∣ N)
    (ht : (heightThreshold η : ℝ) ≤ L (G^2)-L N) :
    (1-η)*L (G^2) < L (radical F) + L G + L (U/w*N) := by
  have h₀ : w ∣ G^2 := by rw [← he]; exact dvd_add (dvd_mul_of_dvd_left hwu _) hwn
  have hu' := Nat.div_pos (Nat.le_of_dvd hu hwu) hw
  have hn' := Nat.div_pos (Nat.le_of_dvd hn hwn) hw
  have hg' := Nat.div_pos (Nat.le_of_dvd (pow_pos hg 2) h₀) hw
  have h₁ : U/w*F^2 + N/w = G^2/w := by
    apply Nat.eq_of_mul_eq_mul_left hw
    rw [mul_add,← mul_assoc,Nat.mul_div_cancel' hwu,Nat.mul_div_cancel' hwn,Nat.mul_div_cancel' h₀,he]
  have h₂ := lmul hw hn'
  have h₃ := lmul hw hg'
  rw [Nat.mul_div_cancel' hwn] at h₂
  rw [Nat.mul_div_cancel' h₀] at h₃
  have ht' : (heightThreshold η : ℝ) ≤ L (G^2/w)-L (N/w) := by linarith only [ht,h₂,h₃]
  have h₄ : U/w*F^2*(G^2/w) ∣ U/w*(F*G)^2 := by
    rw [mul_pow,← mul_assoc]
    exact Nat.mul_dvd_mul dvd_rfl (Nat.div_dvd_of_dvd h₀)
  have h₅ := abc_small_term hη hη' (Nat.mul_pos hu' (pow_pos hf 2)) hn' hu' (Nat.mul_pos hf hg)
    h₁ h₄ ht'
  have hw' : 0 ≤ L w := by simpa [L] using lmono (by decide : 0<1) hw
  rw [h₃,lmul hu' hn,h₂]
  linarith only [h₅,rad_mul hf hg,rad_le hg,mul_nonneg hη.le hw']

theorem pell_cancel_log {U N F G w P : ℕ}
    (hu : 0<U) (hn : 0<N) (hf : 0<F) (hg : 0<G)
    (he : U*F^2+N = G^2) (hw : 0<w) (hwu : w ∣ U) (hwn : w ∣ N)
    (hup : (U/w*N)^10 ≤ P^31) (hp : P^2 ≤ 2*U) (hp' : 2^100≤P)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L (G^2)-L N) :
    996*L F < 1000*L (mass F 1 1) + 4214*L P := by
  have hp₀ : 0<P := by omega
  have h₀ := pell_cancel (by norm_num : (0:ℝ)<1/1000) (by norm_num)
    hu hn hf hg he hw hwu hwn ht
  have h₁ := lmono (Nat.mul_pos hu (pow_pos hf 2)) (show U*F^2 ≤ G^2 by omega)
  have h₂ := lmono (pow_pos hp₀ 2) hp
  have h₃ := lmono (pow_pos (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hu hwu) hw) hn) 10) hup
  have h₄ := lmono (by positivity : 0<(2:ℕ)^100) hp'
  rw [lmul hu (pow_pos hf _),lpow,lpow] at h₁
  rw [lpow,lmul (by decide) hu] at h₂
  rw [lpow] at h₀ h₄
  rw [lpow,lpow] at h₃
  have h₅ := mass_estimate (A:=F) (B:=1) (X:=1) (Y:=1) hf (by decide) (by simp) 1
  rw [gain,mul_one,mul_one,show L (radical 1)=0 by simp [radical,L]] at h₅
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,lpos (by decide : 1<(2:ℕ))]

theorem pell_split {X Y H A B F J D U G N P w g : ℕ}
    (hx : X=Y+1) (hy : 0<Y)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (hf : 0<F) (hj : 0<J) (hd : 0<D)
    (he : D*(X*H+1)=F*J) (hfj : (F.gcd J)^10 ≤ P^g)
    (hd' : D^10≤P) (hh' : (H+1)^10≤P)
    (hu : 0<U) (hn : 0<N) (hg : 0<G)
    (hpell : U*F^2+N = G^2) (hw : 0<w) (hwu : w ∣ U) (hwn : w ∣ N)
    (hup : (U/w*N)^10 ≤ P^31) (hp : P^2≤2*U) (hp' : 2^100≤P)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L (G^2)-L N) :
    F^996 < mass (A*B) (X*Y) 1 ^ 1000 * P^(4414+100*g) := by
  have hp₀ : 0<P := by omega
  have h₀ := pell_cancel_log hu hn hf hg hpell hw hwu hwn hup hp hp' ht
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
  have h₇ := lmono (Nat.mul_pos (pow_pos (mass_pos ..) 1000) (pow_pos hp₀ (4414+100*g))) hh
  rw [lmul (pow_pos (mass_pos ..) _) (pow_pos hp₀ _),lpow,lpow,lpow] at h₇
  norm_num at h₄ h₅ h₆ h₇
  linarith only [h₀,h₃,h₄,h₅,h₆,h₇]


end A211384ABC

#print axioms A211384ABC.pell_split
