import A211384Track22RecoverScalePoly

/-!
# Bounds for the auxiliary rational function on both integration intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

private theorem scale_part0 {u : ℝ} (hl : 2 ≤ u) (hr : u ≤ 3) :
    30*((u-2)^2*(u-3)^2*(4-u)) ≤ u^2 := by
  let x := u-2
  let y := 3-u
  have hx : 0 ≤ x := sub_nonneg.mpr hl
  have hy : 0 ≤ y := sub_nonneg.mpr hr
  rw [← sub_nonneg,show u^2-30*((u-2)^2*(u-3)^2*(4-u)) =
    4*y^6+28*x*y^5+21*x^2*y^4+34*x^3*y^3+76*x^4*y^2+48*x^5*y+9*x^6 by
      unfold x y;ring]
  positivity

private theorem scale_part1 {u : ℝ} (hl : 3 ≤ u) (hr : u ≤ 7/2) :
    30*((u-2)^2*(u-3)^2*(4-u)) ≤ u^2 := by
  let x := u-3
  let y := 7/2-u
  have hx : 0 ≤ x := sub_nonneg.mpr hl
  have hy : 0 ≤ y := sub_nonneg.mpr hr
  rw [← sub_nonneg,show u^2-30*((u-2)^2*(u-3)^2*(4-u)) =
    288*y^5+1536*x*y^4+3032*x^2*y^3+2640*x^3*y^2+948*x^4*y+122*x^5 by
      unfold x y;ring]
  positivity

private theorem scale_part2 {u : ℝ} (hl : 7/2 ≤ u) (hr : u ≤ 15/4) :
    30*((u-2)^2*(u-3)^2*(4-u)) ≤ u^2 := by
  let x := u-7/2
  let y := 15/4-u
  have hx : 0 ≤ x := sub_nonneg.mpr hl
  have hy : 0 ≤ y := sub_nonneg.mpr hr
  rw [← sub_nonneg,show u^2-30*((u-2)^2*(u-3)^2*(4-u)) =
    3904*y^5+14112*x*y^4+17952*x^2*y^3+9904*x^3*y^2+3300*x^4*y+1170*x^5 by
      unfold x y;ring]
  positivity

private theorem scale_part3 {u : ℝ} (hl : 15/4 ≤ u) (hr : u ≤ 4) :
    30*((u-2)^2*(u-3)^2*(4-u)) ≤ u^2 := by
  let x := u-15/4
  let y := 4-u
  have hx : 0 ≤ x := sub_nonneg.mpr hl
  have hy : 0 ≤ y := sub_nonneg.mpr hr
  rw [← sub_nonneg,show u^2-30*((u-2)^2*(u-3)^2*(4-u)) =
    1170*y^5+8400*x*y^4+30304*x^2*y^3+55872*x^3*y^2+49152*x^4*y+16384*x^5 by
      unfold x y;ring]
  positivity

noncomputable def scaleWeight (u : ℝ) := (u-2)^2*(u-3)^2*(4-u)/u^2

theorem scale_weight {u : ℝ} (hl : 2 ≤ u) (hr : u ≤ 4) :
    0 ≤ scaleWeight u ∧ scaleWeight u ≤ 1/30 := by
  have hu : 0 < u := by linarith
  have ht : 0 ≤ 4-u := sub_nonneg.mpr hr
  have hg : 30*((u-2)^2*(u-3)^2*(4-u)) ≤ u^2 := by
    rcases le_total u 3 with hh|hh
    · exact scale_part0 hl hh
    rcases le_total u (7/2) with ha|ha
    · exact scale_part1 hh ha
    rcases le_total u (15/4) with he|he
    · exact scale_part2 ha he
    exact scale_part3 he hr
  unfold scaleWeight
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact hg

theorem scale_interior {u : ℝ} (hl : 9/4 ≤ u) (hr : u ≤ 15/4)
    (hs : 1/4 ≤ |u-3|) : 1/2^14 ≤ scaleWeight u := by
  unfold scaleWeight
  have hu : 0 < u := by linarith
  have hx : (1/4:ℝ)^2 ≤ (u-2)^2 := by gcongr;linarith
  have hy : (1/4:ℝ)^2 ≤ (u-3)^2 := by rw [←sq_abs (u-3)];gcongr
  have hz : (1/4:ℝ) ≤ 4-u := by linarith
  calc
    _ = (1/4:ℝ)^2*(1/4)^2*(1/4)/4^2 := by norm_num
    _ ≤ _ := by gcongr;linarith

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_weight
#print axioms A211384Rounding.LastFall.scale_interior
