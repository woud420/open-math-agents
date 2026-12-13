import A211384ABCPellSplit

/-!
# A sharper mass estimate for the pure Chebyshev factor

For either type of orbit the pure factor has N/w of bounded
height. This saves two powers of P in the mass estimate.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2200000
set_option exponentiation.threshold 70000

theorem pell_base_log {U N F G w P : ℕ}
    (hu : 0<U) (hn : 0<N) (hf : 0<F) (hg : 0<G)
    (he : U*F^2+N = G^2) (hw : 0<w) (hwu : w ∣ U) (hwn : w ∣ N)
    (hup : (U/w*N)^100 ≤ P^201) (hp : P^2 ≤ 2*U) (hp' : 2^100≤P)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L (G^2)-L N) :
    996*L F < 1000*L (mass F 1 1) + 2034*L P := by
  have hp₀ : 0<P := by omega
  have h₀ := pell_cancel (by norm_num : (0:ℝ)<1/1000) (by norm_num)
    hu hn hf hg he hw hwu hwn ht
  have h₁ := lmono (Nat.mul_pos hu (pow_pos hf 2)) (show U*F^2 ≤ G^2 by omega)
  have h₂ := lmono (pow_pos hp₀ 2) hp
  have h₃ := lmono (pow_pos (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hu hwu) hw) hn) 100) hup
  have h₄ := lmono (by positivity : 0<(2:ℕ)^100) hp'
  rw [lmul hu (pow_pos hf _),lpow,lpow] at h₁
  rw [lpow,lmul (by decide) hu] at h₂
  rw [lpow] at h₀ h₄
  rw [lpow,lpow] at h₃
  have h₅ := mass_estimate (A:=F) (B:=1) (X:=1) (Y:=1) hf (by decide) (by simp) 1
  rw [gain,mul_one,mul_one,show L (radical 1)=0 by simp [radical,L]] at h₅
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,lpos (by decide : 1<(2:ℕ))]

theorem pell_base_mass {X Y H A B F J D U G N P w : ℕ}
    (hx : X=Y+1) (hy : 0<Y)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (hf : 0<F) (hj : 0<J) (hd : 0<D)
    (he : D*(X*H+1)=F*J) (hfj : (F.gcd J)^10 ≤ P)
    (hd' : D^25≤P) (hh' : (H+1)^100≤P)
    (hu : 0<U) (hn : 0<N) (hg : 0<G)
    (hpell : U*F^2+N = G^2) (hw : 0<w) (hwu : w ∣ U) (hwn : w ∣ N)
    (hup : (U/w*N)^100 ≤ P^201) (hp : P^2≤2*U) (hp' : 2^100≤P)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L (G^2)-L N) :
    F^996 < mass (A*B) (X*Y) 1 ^ 1000 * P^2184 := by
  have hp₀ : 0<P := by omega
  have h₀ := pell_base_log hu hn hf hg hpell hw hwu hwn hup hp hp' ht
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
  have h₅ := lmono (pow_pos hd 25) hd'
  have h₆ := lmono (pow_pos (Nat.succ_pos H) 100) hh'
  rw [lpow] at h₄ h₅ h₆
  by_contra! hh
  have h₇ := lmono (Nat.mul_pos (pow_pos (mass_pos ..) 1000) (pow_pos hp₀ 2184)) hh
  rw [lmul (pow_pos (mass_pos ..) _) (pow_pos hp₀ _),lpow,lpow,lpow] at h₇
  norm_num at h₄ h₅ h₆ h₇
  linarith only [h₀,h₃,h₄,h₅,h₆,h₇]


end A211384ABC

#print axioms A211384ABC.pell_base_mass
