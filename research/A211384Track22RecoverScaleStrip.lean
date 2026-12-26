import A211384Track22RecoverScalePrice

/-!
# A shifted residue strip supplying interior fits on a finite block
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {J B A : ℕ} {μ : ℝ}

def strip (A b J u x : ℕ) := (u+A*x)%b < b/J

instance (A b J u x : ℕ) : Decidable (strip A b J u x) :=
  inferInstanceAs (Decidable ((u+A*x)%b < b/J))

theorem strip_fit (hj : 100 ≤ J) (hg : 1+60/J ≤ μ)
    {p m : ℕ} (hl : 12*(m:ℝ)+12/J ≤ μ*p+3)
    (hu : μ*p+3 ≤ 12*(m:ℝ)+48/J) :
    ∃ t, ScaleFit μ J p t := by
  have h₀ : (100:ℝ) ≤ J := by exact_mod_cast hj
  have hp : 0 < (J:ℝ) := by linarith
  have h₁ : 48/(J:ℝ) ≤ 1 := by rw [div_le_iff₀ hp];linarith
  have h₂ : 0 ≤ μ*p := mul_nonneg (le_trans (by positivity) hg) (Nat.cast_nonneg _)
  have hm : 0 < m := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero] at hu
    linarith
  let t := 12*m-3
  have ht : (t:ℝ) = 12*(m:ℝ)-3 := by
    unfold t
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [div_eq_mul_inv] at hg hl hu
  refine ⟨t,by unfold t;omega,?_,?_⟩ <;>
    rw [ht,div_eq_mul_inv] <;> linarith only [hg,hl,hu,(by positivity : 0 ≤ (J:ℝ)⁻¹)]

theorem strip_offset (hj : 100 ≤ J) (hb : J ≤ b) (hg : 1+60/J ≤ μ) (p : ℕ) :
    ∃ u : ℕ, 12*((u:ℝ)/b)+12/J ≤ μ*p+3 ∧ μ*p+3 ≤ 12*((u:ℝ)/b)+24/J := by
  have hl : (100:ℝ) ≤ J := by exact_mod_cast hj
  have ht : (J:ℝ) ≤ b := by exact_mod_cast hb
  have hJ : (0:ℝ) < J := by linarith
  have hB : (0:ℝ) < b := by linarith
  have ha : 0 ≤ μ := le_trans (by positivity) hg
  let X := (μ*p+3)/12-1/J
  have hx : 0 ≤ X := by
    have he : 1/(J:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    unfold X
    linarith [mul_nonneg ha (Nat.cast_nonneg p)]
  let u := ⌊X*b⌋₊
  have hc : (u:ℝ)/b ≤ X := (div_le_iff₀ hB).mpr (Nat.floor_le (by positivity))
  have hd : X ≤ (u:ℝ)/b + 1/J := by
    refine le_trans ?_ (add_le_add_right (one_div_le_one_div_of_le hJ ht) _)
    rw [←add_div,le_div_iff₀ hB]
    exact (Nat.lt_floor_add_one _).le
  refine ⟨u,?_,?_⟩ <;> unfold X at hc hd <;> rw [div_eq_mul_inv _ (J:ℝ)] at hc hd ⊢ <;>
    linarith only [hc,hd]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.strip_fit
#print axioms A211384Rounding.LastFall.strip_offset
