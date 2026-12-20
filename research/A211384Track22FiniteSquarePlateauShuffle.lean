import A211384Track22FiniteSquarePlateauSandwich

/-!
# Rounding recovers exact products from the real-power estimate
-/
namespace A211384Rounding

variable {D i j t m M k B b z r w n : ℕ} {s : ℝ}

private theorem estimate_product {u v W U V L E : ℝ}
    (h₀ : 2≤L) (h₁ : 0≤E) (h₂ : E*L≤1/4)
    (hu : |u-U|≤E) (hv : |v-V|≤E) (hw : |W-U*V|≤E)
    (hp : 0≤U) (hq : 0≤V) (hr : U≤L) (ht : V≤L) :
    |u*v-W|<1 := by
  have hv' : |v|≤L+1 := by
    rw [abs_le] at hv
    have := mul_le_mul_of_nonneg_left h₀ h₁
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₃ := mul_le_mul hu hv' (abs_nonneg v) h₁
  have h₄ := mul_le_mul hv hr hp h₁
  rw [←abs_mul] at h₃
  have h₅ : |(v-V)*U|≤E*L := by rw [abs_mul,abs_of_nonneg hp];exact h₄
  rw [abs_le] at h₃ h₅ hw
  have h₆ := mul_le_mul_of_nonneg_left h₀ h₁
  rw [abs_lt]
  constructor <;> linarith

def gridSize (k M : ℕ) := 12*M*(gridWidth k M*M)

theorem TripleCap.grid_product (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r) (hk : 1≤k) (hs : 0≤s) (ht : s≤k)
    (he : (3:ℝ)^s=r) (hi : 2≤ i) (hj : 2≤j) (hM : i*j≤M)
    (hw : 576*(gridSize k M)^5*z≤w) (hl : w<n) :
    Q (i*j) z=Q i z*Q j z := by
  have h₀ := Nat.le_mul_of_pos_left j (by omega : 0< i)
  have h₁ := Nat.le_mul_of_pos_right i (by omega : 0<j)
  have ha (m : ℕ) (hm : 2≤m) (hL : m≤M) :=
    h.grid_near hn hz hr hk hs ht he hm hL (Nat.le_refl _)
      (by rfl : 12*M*(gridWidth k M*M)≤gridSize k M) hw hl
  have hc := ha (i*j) (by omega) hM
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)] at hc
  have hb (m : ℕ) (hm : m≤M) : (m:ℝ)^s≤((M:ℝ)+1)^k := by
    rw [←Real.rpow_natCast]
    exact le_trans (Real.rpow_le_rpow (by positivity) (by
      have h' : (m:ℝ)≤M := by exact_mod_cast hm
      linarith) hs) (Real.rpow_le_rpow_of_exponent_le (by linarith) ht)
  have h₂ : 2≤((M:ℝ)+1)^k := by
    have h' : (2:ℝ)≤M := by exact_mod_cast (by omega : 2≤M)
    have := pow_le_pow_right₀ (by linarith : 1≤(M:ℝ)+1) hk
    simp only [pow_one] at this
    linarith
  have h₃ : 1≤(2:ℝ)^(2*k) := one_le_pow₀ (by norm_num)
  have h₄ : 1/(4*2^(2*k)*((M:ℝ)+1)^k) * ((M:ℝ)+1)^k ≤ 1/4 := by
    field_simp
    linarith
  have h₅ := estimate_product h₂ (by positivity) h₄ (ha i hi (by omega)) (ha j hj (by omega))
    hc (by positivity) (by positivity) (hb i (by omega)) (hb j (by omega))
  apply Nat.cast_injective (R:=ℤ)
  have h₆ : |(Q i z:ℤ)*(Q j z:ℤ)-(Q (i*j) z:ℤ)|<1 := by exact_mod_cast h₅
  rw [Nat.cast_mul]
  exact (sub_eq_zero.mp (Int.abs_lt_one_iff.mp h₆)).symm

end A211384Rounding
#print axioms A211384Rounding.TripleCap.grid_product
