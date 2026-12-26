import A211384Track22RecoverMarkPair
import A211384Track22RecoverMarkPNT

/-!
# Counting primes in a fixed progression inside the two slow intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset
open scoped Topology

private noncomputable def apSection (m c : ℕ) (x : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊x⌋₊).filter fun p => p.Prime ∧ p ≡ c [MOD m]

private theorem ap_log_limit {m c : ℕ} (hm : 0 < m) (hc : c.Coprime m)
    {v : ℝ} (hv : 0 < v) :
    Tendsto (fun z : ℕ => (∑ p ∈ apSection m c (v*z), Real.log p)/z)
      atTop (𝓝 (v * (m.totient : ℝ)⁻¹)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hp := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hc
  have hz := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hv
  apply ((hp.comp hz).const_mul v).congr
  intro z
  change v * ((∑ p ∈ apSection m c (v*z), Real.log p)/(v*z)) = _
  rw [mul_div_assoc',mul_div_mul_left _ _ hv.ne']

noncomputable def apBand (m c z : ℕ) :=
  apSection m c ((11/15:ℝ)*z) \ apSection m c ((7/10:ℝ)*z)

theorem ap_position {m : ℕ} (hz : 50 ≤ z) (hp : p ∈ apBand m c z) :
    (2*z+2)/3 < p ∧ 4*p+2 ≤ 3*z ∧ p.Prime ∧ p ≡ c [MOD m] := by
  obtain ⟨hx,hy⟩ := mem_sdiff.mp hp
  obtain ⟨hu,hh⟩ := mem_filter.mp hx
  obtain ⟨hv,hw⟩ := mem_Ioc.mp hu
  have hf := (Nat.le_floor_iff (by positivity)).mp hw
  have hl : (7/10:ℝ)*z < p := lt_of_not_ge fun h =>
    hy (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hv,Nat.le_floor h⟩,hh⟩)
  have h₁ : 15*p ≤ 11*z := by exact_mod_cast (show (15:ℝ)*p ≤ 11*z by linarith)
  have h₂ : 7*z < 10*p := by exact_mod_cast (show (7:ℝ)*z < 10*p by linarith)
  exact ⟨by omega,by omega,hh⟩

theorem ap_mass {m : ℕ} (hm : 0 < m) (hc : c.Coprime m) :
    ∀ᶠ z : ℕ in atTop, (z:ℝ) <
      (60:ℝ)*m.totient * ∑ p ∈ apBand m c z, Real.log p := by
  have hφ : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hh := (ap_log_limit hm hc (by norm_num : (0:ℝ) < 11/15)).sub
    (ap_log_limit hm hc (by norm_num : (0:ℝ) < 7/10))
  have hgt : (60*(m.totient:ℝ))⁻¹ < 11/15*(m.totient:ℝ)⁻¹ - 7/10*(m.totient:ℝ)⁻¹ := by
    field_simp
    norm_num
  filter_upwards [hh.eventually (lt_mem_nhds hgt),eventually_gt_atTop 0] with z hz hz'
  have hs : apSection m c ((7/10:ℝ)*z) ⊆ apSection m c ((11/15:ℝ)*z) :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg z))))
  rw [apBand,sum_sdiff_eq_sub hs]
  rw [← sub_div] at hz
  have hp : (0:ℝ) < z := by exact_mod_cast hz'
  have hw := (lt_div_iff₀ hp).mp hz
  rwa [← inv_mul_lt_iff₀ (by positivity : 0 < 60*(m.totient:ℝ))]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.ap_position
#print axioms A211384Rounding.LastFall.ap_mass
