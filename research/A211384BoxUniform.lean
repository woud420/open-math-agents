import A211384BoxInterval

/-!
# Uniform power saving for reciprocal phases

With K on the scale p^(1/20), the bound is uniform for M ≫ √p,
U ≪ M and 1 ≪ |θ|/M² ≪ p^(1/4). The final exponent allows room for
a small power of p in the frequency.
-/

noncomputable section
namespace A211384Box
open Finset

def reciprocalConstant (D : ℝ) :=
  2*D + 2*Real.pi*D^3 + D^3*(1+2*D) + D^2 + 3*D

theorem reciprocalConstant_pos {D : ℝ} (hD : 0 < D) : 0 < reciprocalConstant D := by
  unfold reciprocalConstant
  positivity

private theorem expand {K D M θ : ℝ} (hK : 0 < K) (hM : 0 < M) (ht : 0 < θ) :
    ((D*M/K^2) * (2/(1/K) + 2*Real.pi*θ*(K^2)^3/M^3) +
      (θ/M^2+2) * ((1/K)*(D*M)^3/(θ*K^2)+1)*K^2 + K^2) * K =
      2*D*M + 2*Real.pi*D*(θ/M^2)*K^5 +
        D^3*(1+2/(θ/M^2))*M + (θ/M^2)*K^3 + 3*K^3 := by
  field_simp
  ring

private theorem collect {K D M T : ℝ} (hK : 1 ≤ K) (hM : 0 < M) (hD : 0 < D)
    (ht₀ : 1/D ≤ T) (ht₁ : T ≤ D*K^5) (hsize : K^10 ≤ D*M) :
    2*D*M + 2*Real.pi*D*T*K^5 +
      D^3*(1+2/T)*M + T*K^3 + 3*K^3 ≤ reciprocalConstant D * M := by
  have hK' : 0 < K := by linarith
  have h₀ : 2/T ≤ 2*D := by
    calc
      _ ≤ 2/(1/D) := div_le_div_of_nonneg_left (by norm_num) (by positivity) ht₀
      _ = _ := by field_simp
  have h₁ : 2*Real.pi*D*T*K^5 ≤ 2*Real.pi*D^3*M := by
    calc
      _ ≤ 2*Real.pi*D*(D*K^5)*K^5 := by gcongr
      _ = 2*Real.pi*D^2*K^10 := by ring
      _ ≤ 2*Real.pi*D^2*(D*M) := by gcongr
      _ = _ := by ring
  have h₂ : D^3*(1+2/T)*M ≤ D^3*(1+2*D)*M := by gcongr
  have h₃ : T*K^3 ≤ D^2*M := by
    calc
      _ ≤ D*K^5*K^3 := by gcongr
      _ = D*K^8 := by ring
      _ ≤ D*K^10 := by gcongr; norm_num
      _ ≤ D*(D*M) := by gcongr
      _ = _ := by ring
  have h₄ := (pow_le_pow_right₀ hK (by decide : 3 ≤ 10)).trans hsize
  unfold reciprocalConstant
  linarith

theorem reciprocal {L R K : ℕ} {θ D M : ℝ} (hK : 0 < K) (hM : 0 < M) (hD : 0 < D)
    (hL : M ≤ L) (hR : (R:ℝ) ≤ D*M)
    (ht₀ : 1/D ≤ |θ|/M^2) (ht₁ : |θ|/M^2 ≤ D*K^5)
    (hsize : (K:ℝ)^10 ≤ D*M) :
    ‖∑ m ∈ Ico L R, E (θ/m)‖ ≤ reciprocalConstant D * M / K := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have ht : θ ≠ 0 := by
    intro he
    rw [he, abs_zero, zero_div] at ht₀
    exact (by positivity : (0:ℝ) < 1/D).not_ge ht₀
  have hi := interval (J:=K^2) (d:=(1:ℝ)/K) (by positivity) ht hM
    (mul_pos hD hM) (by positivity) hL hR
  rw [Nat.cast_pow] at hi
  apply hi.trans
  rw [le_div_iff₀ hK', expand hK' hM (abs_pos.mpr ht)]
  exact collect (by exact_mod_cast hK : (1:ℝ) ≤ K) hM hD ht₀ ht₁ hsize

end A211384Box
