import A211384SixthTaylor

/-!
# The product of the eight linear forms

The forms are (C−αF)^j F^(6−j) for j = 0,...,6 and
4L−A P(C−αF,αF). Their coefficient matrix in the coordinates
C^j F^(6−j), L is triangular with determinant four.
-/

namespace A211384Sixth
open Finset
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 10000

def product (A α C F L : ℝ) :=
  (∏ j ∈ range 7, |(C-α*F)^j*F^(6-j)|) * |4*L-A*poly (C-α*F) (α*F)|

private theorem expand {x f : ℝ} (hx : 0≤x) (hf : 0≤f) :
    (∏ j ∈ range 7, |x^j*f^(6-j)|)=(x*f)^21 := by
  have h (j : ℕ) : |x^j*f^(6-j)|=x^j*f^(6-j) := abs_of_nonneg (by positivity)
  simp only [h]
  norm_num [Finset.prod_range_succ]
  ring

private theorem error_bound {X H E D : ℝ}
    (hh : 1024 ≤ H) (hd : 0<D) (hx : X ≤ H^4) (he : E≤2*D*X) :
    16*D/H+22000*E*(2/H)^8 ≤ 17*D/H := by
  have hp : 0<H := by linarith
  have h₁ : E ≤ 2*D*H^4 := he.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have h₂ : 11264000*D*H^4 ≤ D*H^7 := by
    have h₃ : 11264000 ≤ H^3 := by
      exact le_trans (by norm_num : (11264000:ℝ) ≤ 1024^3)
        (pow_le_pow_left₀ (by norm_num) hh 3)
    nlinarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : 0≤D*H^4)]
  field_simp
  nlinarith only [h₁,h₂]

private theorem first {A α C F L H E D : ℝ}
    (hc : 0<C) (hf : 0<F) (hh : 0<H) (hd : 0<D)
    (hx : 0≤C-α*F) (hu : H*(C-α*F) ≤ 2*C)
    (he : |4*L-A*poly (C-α*F) (α*F)| ≤ 17*D/H)
    (hc₀ : C^6≤E) (hf₀ : F^6≤E) :
    (product A α C F L)^2*H^44 ≤ (17*2^21)^2*D^2*E^14 := by
  have h₁ : C-α*F ≤ 2*C/H := (le_div_iff₀ hh).mpr (by rwa [mul_comm])
  have h₂ : product A α C F L ≤ (2*C/H*F)^21*(17*D/H) := by
    unfold product
    rw [expand hx hf.le]
    gcongr
  have hp : 0 ≤ product A α C F L := by
    unfold product
    rw [expand hx hf.le]
    positivity
  have h₃ : (C*F)^42 ≤ E^14 := by
    have hm := pow_le_pow_left₀ (by positivity) (mul_le_mul hc₀ hf₀
      (by positivity) ((by positivity : 0≤C^6).trans hc₀)) 7
    rw [←mul_pow,←pow_mul,←sq,←pow_mul] at hm
    exact hm
  calc
    _ ≤ ((2*C/H*F)^21*(17*D/H))^2*H^44 := by gcongr
    _ = (17*2^21)^2*D^2*(C*F)^42 := by field_simp
    _ ≤ _ := by gcongr


private theorem sharp {H E D X P : ℝ} (hh : 2^2000 ≤ H)
    (he : 0≤E) (hd : 0<D) (hx : 0≤X)
    (hd' : D^100 ≤ H) (hx' : X^32 ≤ H^100) (he' : E≤2*D*X)
    (hp : P^2*H^44 ≤ (17*2^21)^2*D^2*E^14) :
    P^40*H ≤ 1 := by
  have h₀ : 1<H := lt_of_lt_of_le (by norm_num) hh
  have hH : 0<H := lt_trans zero_lt_one h₀
  have h₁ : P^2*H^44 ≤ 2^66*D^16*X^14 := by
    apply hp.trans
    calc
      _ ≤ (17*2^21)^2*D^2*(2*D*X)^14 := by gcongr
      _ = ((17*2^21)^2*2^14)*D^16*X^14 := by ring
      _ ≤ _ := by gcongr;norm_num
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 400
  have h₃ : (2:ℝ)^(66*400) ≤ H^14 := by
    exact (by
      rw [←pow_mul]
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by decide) :
        (2:ℝ)^(66*400) ≤ (2^2000)^14).trans
      (pow_le_pow_left₀ (by positivity) hh _)
  have h₄ : D^(16*400) ≤ H^64 := by
    rw [show 16*400=100*64 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hd' _
  have h₅ : X^(14*400) ≤ H^17500 := by
    rw [show 14*400=32*175 by decide,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hx' 175).trans (by rw [←pow_mul])
  have h₆ := mul_le_mul (mul_le_mul h₃ h₄ (by positivity) (by positivity)) h₅
    (pow_nonneg hx _) (mul_nonneg (pow_nonneg hH.le _) (pow_nonneg hH.le _))
  rw [mul_pow,←pow_mul,←pow_mul,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul] at h₂
  have h₇ : P^(2*400)*H^(44*400) ≤ H^17580 :=
    h₂.trans (h₆.trans (by rw [←pow_add,←pow_add];exact pow_le_pow_right₀ h₀.le (by decide)))
  have h₈ : (P^40*H)^20 ≤ 1^20 := by
    apply le_of_mul_le_mul_right _ (pow_pos hH 17580)
    rw [mul_pow,←pow_mul,mul_assoc,←pow_add,one_pow,one_mul]
    exact h₇
  exact le_of_not_gt fun h => h₈.not_gt
    (pow_lt_pow_left₀ h (by norm_num) (by decide : 20≠0))


theorem product_bound {A B C F H D L X : ℕ} {α : ℝ}
    (ha : 0<A) (hb : 0<B) (hc : 0<C) (hf : 0<F)
    (hh : 2^2000 ≤ H) (hd : 0<D)
    (hα : 0<α) (hα' : α^6=(B:ℝ)/A)
    (h₁ : A*C^6+2*D=B*F^6+H*L) (h₂ : A*C^6+B*F^6+H*D=H^2*L)
    (h₃ : B*F^6 ≤ A*C^6)
    (hd' : D^100 ≤ H) (hx : X^32 ≤ H^100) (he : A*C^6 ≤ 2*D*X) :
    (product A α C F L)^40 * H ≤ 1 := by
  have hp : 0<H := lt_of_lt_of_le (by positivity) hh
  obtain ⟨h₄,h₅,h₆⟩ := taylor ha hp hc hα hα' h₁ h₂ h₃
  have h₇ : 1024 ≤ H := le_trans (by decide) hh
  have h₈ : X ≤ H^4 := by
    apply (Nat.pow_left_strictMono (by decide : 32≠0)).le_iff_le.mp
    rw [←pow_mul]
    exact hx.trans (Nat.pow_le_pow_right hp (by decide))
  have h₉ : C^6 ≤ A*C^6 := Nat.le_mul_of_pos_left _ ha
  have h₁₀ : F^6 ≤ A*C^6 := (Nat.le_mul_of_pos_left _ hb).trans h₃
  have hh₀ : (2:ℝ)^2000 ≤ H := by exact_mod_cast hh
  have he₀ : (A:ℝ)*C^6≤2*D*X := by exact_mod_cast he
  have hd₀ : 0<(D:ℝ) := by positivity
  have h₁₁ := error_bound (by exact_mod_cast h₇ : (1024:ℝ) ≤ H) hd₀
    (by exact_mod_cast h₈ : (X:ℝ)≤H^4) he₀
  apply sharp hh₀ (by positivity) hd₀ (by positivity) (by exact_mod_cast hd')
    (by exact_mod_cast hx) he₀
  exact first (by positivity) (by positivity) (by positivity) hd₀ h₄ h₅ (h₆.trans h₁₁)
    (by exact_mod_cast h₉) (by exact_mod_cast h₁₀)

end A211384Sixth
