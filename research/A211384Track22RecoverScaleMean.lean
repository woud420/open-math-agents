import A211384Track22RecoverScaleWeight

/-!
# Signed integrals for log three halves and log four thirds
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Polynomial
variable {x y u : ℝ}

noncomputable def scaleI (n : ℕ) (x : ℝ) :=
  logPrimitive (scalePoly n) (2*n) x

theorem scale_mean (hn : Even n) (hx : 2 ≤ x) (hy : x < y) :
    ∃ u ∈ Set.Ioo x y, scaleI n y-scaleI n x =
      (u-3)/u*scaleWeight u^n*(y-x) := by
  let P := scalePoly n
  have hx' : 0 < x := by linarith
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (logPrimitive P (2*n))
    (fun u => P.eval₂ (Int.castRingHom ℝ) u / u^(2*n+1)) hy
    (fun u hu => (logPrimitive_deriv (hx'.trans_le hu.1) P _).continuousAt.continuousWithinAt)
    (fun u hu => logPrimitive_deriv (hx'.trans hu.1) P _)
  have h : 0 < u := hx'.trans hu.1
  have hg : P.eval₂ (Int.castRingHom ℝ) u / u^(2*n+1) =
      (u-3)/u*scaleWeight u^n := by
    simp only [P,scalePoly,eval₂_mul,eval₂_pow,eval₂_sub,eval₂_X,eval₂_C,
      Int.coe_castRingHom,Int.cast_ofNat]
    rw [scaleWeight,pow_succ,pow_succ,div_pow,mul_pow,mul_pow,←neg_sub 4 u,hn.neg_pow,
      pow_mul,pow_mul,pow_mul]
    field_simp
  refine ⟨u,hu,?_⟩
  rw [←hg,he,div_mul_cancel₀ _ (sub_pos.mpr hy).ne']
  rfl

theorem scale_abs (hn : Even n) (hx : 2 ≤ x) (hy : y ≤ 4) (h : y=x+1) :
    |scaleI n y-scaleI n x| ≤ 1/30^n := by
  obtain ⟨u,hu,he⟩ := scale_mean hn hx (show x < y by linarith)
  have h₁ := hx.trans hu.1.le
  have h₂ := hu.2.le.trans hy
  obtain ⟨hl,hr⟩ := scale_weight h₁ h₂
  have hh : |(u-3)/u| ≤ 1 := by
    rw [abs_div,abs_of_pos (show 0 < u by linarith),div_le_iff₀ (by linarith : 0 < u),
      one_mul,abs_le]
    constructor <;> linarith
  rw [he,show y-x=1 by linarith,mul_one,abs_mul,abs_pow,abs_of_nonneg hl]
  exact (mul_le_mul hh (pow_le_pow_left₀ hl hr n) (by positivity) (by norm_num)).trans
    (by rw [one_mul,div_pow,one_pow])

theorem scale_mono (hn : Even n) (hx : 2 ≤ x) (hy : y ≤ 4) (h : x < y) :
    (y ≤ 3 → scaleI n y ≤ scaleI n x) ∧ (3 ≤ x → scaleI n x ≤ scaleI n y) := by
  obtain ⟨u,hu,he⟩ := scale_mean hn hx h
  have hl := (scale_weight (hx.trans hu.1.le) (hu.2.le.trans hy)).1
  have hp : 0 < u := by linarith [hu.1]
  have ht := sub_pos.mpr h
  constructor
  · intro h₁
    rw [←sub_nonpos,he]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu.2.le.trans h₁)) hp.le)
        (by positivity)) ht.le
  intro h₁
  rw [←sub_nonneg,he]
  have := sub_nonneg.mpr (h₁.trans hu.1.le)
  positivity

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_mean
#print axioms A211384Rounding.LastFall.scale_abs
#print axioms A211384Rounding.LastFall.scale_mono
