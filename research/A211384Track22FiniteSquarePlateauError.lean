import A211384Track22FiniteSquareDifferenceRoot

/-!
# Precision needed to recognize a real power from above and below
-/
namespace A211384Rounding

def gridWidth (k M : ℕ) := 8 * 2^(2*k)*k*(M+1)^k*(M+1)^k

theorem gridWidth_pos {k M : ℕ} (hk : 1≤k) : 0 < gridWidth k M := by
  unfold gridWidth
  positivity

private theorem nearPower {s x y : ℝ} {k M : ℕ}
    (hk : 1≤k) (_hs : 0≤s) (ht : s≤k)
    (hx : 1≤x) (hy : y≤M+1) (hh : x≤y)
    (hd : (y-x)*gridWidth k M≤2) :
    y^s-x^s ≤ 1/(4*2^(2*k)*((M:ℝ)+1)^k) := by
  have hp : 0<(gridWidth k M:ℝ) := by exact_mod_cast gridWidth_pos hk
  have hu : (gridWidth k M:ℝ)=8*2^(2*k)*k*((M:ℝ)+1)^k*((M:ℝ)+1)^k := by
    unfold gridWidth
    push_cast
    rfl
  rcases hh.eq_or_lt with he|hl
  · rw [he,sub_self]
    positivity
  have h₀ : ∀ z : ℝ, 1≤z → HasDerivAt (fun u : ℝ=>u^s) (s*z^(s-1)) z :=
    fun z hz => Real.hasDerivAt_rpow_const (.inl (by linarith))
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ=>u^s)
    (fun z=>s*z^(s-1)) hl
    (fun u hu => (h₀ u (by exact le_trans hx hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => h₀ u (le_trans hx hu.1.le))
  have ha := Real.rpow_le_rpow_of_exponent_le (le_trans hx hc.1.le)
    (show s-1≤(k:ℝ) by linarith)
  rw [Real.rpow_natCast] at ha
  have hb := pow_le_pow_left₀ (show 0≤c by linarith [hc.1])
    (le_trans hc.2.le hy) k
  have hv : s*c^(s-1)≤k*((M:ℝ)+1)^k :=
    mul_le_mul ht (le_trans ha hb) (Real.rpow_nonneg (by linarith [hc.1]) _) (by positivity)
  rw [h] at hv
  rw [div_le_iff₀ (by linarith : 0<y-x)] at hv
  rw [le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right hv (by positivity))
  rw [hu] at hd
  linarith

theorem nearPowerSandwich {s v x y : ℝ} {k M m : ℕ}
    (hk : 1≤k) (hs : 0≤s) (ht : s≤k) (hm : 2≤m) (hM : m≤M)
    (hx : 1≤x) (hy : y≤M+1)
    (h₁ : x≤m) (h₂ : (m:ℝ)≤y)
    (h₃ : (y-m)*gridWidth k M≤2) (h₄ : (m-x)*gridWidth k M≤2)
    (h₅ : x^s≤v) (h₆ : v≤y^s) :
    |v - (m:ℝ)^s|≤1/(4*2^(2*k)*((M:ℝ)+1)^k) := by
  have hi : (2:ℝ)≤m := by exact_mod_cast hm
  have hu : (m:ℝ)≤M := by exact_mod_cast hM
  have hl := nearPower hk hs ht hx (by linarith) h₁ h₄
  have hr := nearPower hk hs ht (by linarith) hy h₂ h₃
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end A211384Rounding
#print axioms A211384Rounding.nearPowerSandwich
