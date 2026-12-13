import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Approximations for simultaneous sixth powers

A centered sextic has no term of degree five. This makes the
first-order correction to its real sixth root of size 1/x.
-/

namespace A211384ABC.UpperSlope

set_option maxHeartbeats 2400000

def Approx (M d A B x s : ℝ) : Prop :=
  |d*s^6-d*A*x^6-B*x^4| ≤ M*x^3

private theorem sixth_error {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    |s-t| * t^5 ≤ |s^6-t^6| := by
  let z := s^5+s^4*t+s^3*t^2+s^2*t^3+s*t^4
  have hz : 0≤z := by unfold z;positivity
  rw [show s^6-t^6=(s-t)*(t^5+z) by unfold z;ring,abs_mul,
    abs_of_nonneg (by positivity : 0≤t^5+z)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hz) (abs_nonneg _)

private theorem linearize {M x d a s B : ℝ} (hm : 100≤M) (hx : M^2≤x)
    (hd : 1≤d) (hd' : d≤M) (ha : 1≤a) (ha' : a≤M) (hs : 0≤s)
    (hb : |B|≤M) (he : Approx M d (a^6) B x s) :
    |6*d*a^5*x*(s-a*x)-B| * x ≤ M^12 := by
  have hm₀ : 1≤M := by linarith
  have hx₀ : 1≤x := (one_le_pow₀ hm₀).trans hx
  have hx' : 0<x := by linarith
  have hd₀ : 0<d := by linarith
  have ha₀ : 0<a := by linarith
  let e := s-a*x
  have h₀ : |e| * x ≤ 2*M := by
    have h₁ := sixth_error hs (show 0≤a*x by positivity)
    have h₂ : |d*s^6-d*a^6*x^6| ≤ 2*M*x^4 := by
      have h₃ := abs_sub_abs_le_abs_sub (d*s^6-d*a^6*x^6) (B*x^4)
      rw [abs_mul,abs_pow,abs_of_pos hx'] at h₃
      have h₄ := mul_le_mul_of_nonneg_right hb (show 0≤x^4 by positivity)
      have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx₀ (by decide : 3≤4))
        (by linarith : 0≤M)
      unfold Approx at he
      linarith only [h₃,h₄,h₅,he]
    have h₃ : |e| * x^5 ≤ 2*M*x^4 := by
      rw [show d*s^6-d*a^6*x^6=d*(s^6-(a*x)^6) by ring,abs_mul,abs_of_pos hd₀] at h₂
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx'.le
        (le_mul_of_one_le_left hx'.le ha) 5) (abs_nonneg e)).trans
        (h₁.trans ((le_mul_of_one_le_left (abs_nonneg _) hd).trans h₂))
    apply le_of_mul_le_mul_right _ (show 0<x^4 by positivity)
    linarith only [h₃]
  have h₁ : |e|≤1 := by
    apply le_of_mul_le_mul_right _ hx'
    nlinarith only [hm,hx,h₀]
  let t := a*x
  let R := 15*t^4+20*t^3*e+15*t^2*e^2+6*t*e^3+e^4
  have ht : 1≤t := one_le_mul_of_one_le_of_one_le ha hx₀
  have ht₀ : 0<t := by linarith
  have hR : |R|≤57*t^4 := by
    unfold R
    refine le_trans (abs_add_le _ _) ?_
    refine le_trans (add_le_add_left (abs_add_le _ _) _) ?_
    refine le_trans (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) ?_
    refine le_trans (add_le_add_left (add_le_add_left (add_le_add_left
      (abs_add_le _ _) _) _) _) ?_
    simp only [abs_mul,abs_pow,abs_of_pos ht₀]
    norm_num only [abs_of_pos (show 0<(15:ℝ) by norm_num),abs_of_pos (show 0<(20:ℝ) by norm_num),
      abs_of_pos (show 0<(6:ℝ) by norm_num)]
    calc
      _ ≤ 15*t^4+20*t^4*1+15*t^4*1^2+6*t^4*1^3+1^4 := by
        have ht₁ := le_self_pow₀ ht (by decide : 4≠0)
        gcongr <;> first | exact ht | norm_num
      _ ≤ _ := by linarith only [one_le_pow₀ (n:=4) ht]
  have h₂ : |d*e^2*R|≤M^10*x^2 := by
    rw [abs_mul,abs_mul,abs_of_pos hd₀,abs_pow]
    calc
      _ ≤ M*|e|^2*(57*t^4) := by gcongr
      _ = 57*M*a^4*(|e| * x)^2*x^2 := by unfold t;ring
      _ ≤ 57*M*M^4*(2*M)^2*x^2 := by gcongr
      _ = 228*M^7*x^2 := by ring
      _ ≤ M^3*M^7*x^2 := by
        gcongr
        nlinarith only [hm,pow_le_pow_right₀ hm₀ (by decide : 2≤3)]
      _ = _ := by ring
  change |6*d*a^5*x*e-B| * x ≤ M^12
  apply le_of_mul_le_mul_right _ (show 0<x^3 by positivity)
  rw [mul_assoc,←abs_of_pos (show 0<x*x^3 by positivity),←abs_mul]
  have h₃ : (6*d*a^5*x*e-B)*(x*x^3) = d*s^6-d*a^6*x^6-B*x^4-d*e^2*R := by
    unfold R t e
    ring
  rw [h₃]
  apply (abs_sub ..).trans
  apply (add_le_add he h₂).trans
  calc
    _ ≤ M^10*x^3+M^10*x^3 := by
      have := le_self_pow₀ hm₀ (by decide : 10≠0)
      gcongr
      norm_num
    _ = 2*M^10*x^3 := by ring
    _ ≤ M^2*M^10*x^3 := by gcongr;nlinarith
    _ = _ := by ring

private theorem combine {x y a s t B K E : ℝ} (hx : 0<x) (hy : x≤y)

    (hs : |K*x*(s-a*x)-B| * x ≤ E)
    (ht : |K*y*(t-a*y)-B| * y ≤ E) :
    |K*(y*s-x*t)-B*(y/x-x/y)| * x ≤ 2*E*(y/x) := by
  have hy₀ : 0<y := hx.trans_le hy
  have h₁ : x/y≤y/x := by rw [div_le_div_iff₀ hy₀ hx];gcongr
  have h₂ : |K*y*(t-a*y)-B| * x ≤ E :=
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans ht
  rw [show K*(y*s-x*t)-B*(y/x-x/y) =
      (K*x*(s-a*x)-B)*(y/x)-(K*y*(t-a*y)-B)*(x/y) by field_simp;ring]
  apply (mul_le_mul_of_nonneg_right (abs_sub ..) hx.le).trans
  rw [add_mul,abs_mul,abs_mul,abs_of_pos (div_pos hx hy₀),abs_of_pos (div_pos hy₀ hx),
    mul_right_comm _ (y/x),mul_right_comm _ (x/y)]
  have h₃ : 0≤E := (mul_nonneg (abs_nonneg _) hx.le).trans hs
  calc
    _ ≤ E*(y/x)+E*(y/x) := by gcongr
    _ = _ := by ring

private theorem norm_error {u v x E : ℝ} (hx : 0<x) (h : |u-v| * x ≤ E) :
    |u^6-v^6| * x ≤ 6*(|u|+|v|)^5*E := by
  let D := u^5+u^4*v+u^3*v^2+u^2*v^3+u*v^4+v^5
  have h₁ : |D| ≤ 6*(|u|+|v|)^5 := by
    unfold D
    refine le_trans (abs_add_le _ _) ?_
    refine le_trans (add_le_add_left (abs_add_le _ _) _) ?_
    refine le_trans (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) ?_
    refine le_trans (add_le_add_left (add_le_add_left (add_le_add_left
      (abs_add_le _ _) _) _) _) ?_
    refine le_trans (add_le_add_left (add_le_add_left (add_le_add_left
      (add_le_add_left (abs_add_le _ _) _) _) _) _) ?_
    simp only [abs_mul,abs_pow]
    nlinarith only [show 0≤|u|^5 by positivity,show 0≤|v|^5 by positivity,
      show 0≤|u|^4*|v| by positivity,show 0≤|u|^3*|v|^2 by positivity,
      show 0≤|u|^2*|v|^3 by positivity,show 0≤|u| * |v|^4 by positivity]
  rw [show u^6-v^6=D*(u-v) by unfold D;ring,abs_mul,mul_assoc]
  exact mul_le_mul h₁ h (by positivity) (by positivity)

theorem estimate {M x y d A B s t : ℝ}
    (hm : 100≤M) (hx : M^20≤x) (hy : x≤y)
    (hd : 1≤d) (hd' : d≤M) (ha : 1≤A) (ha' : A≤M) (hb : |B|≤M)
    (hs : 0≤s) (ht : 0≤t)
    (he : Approx M d A B x s) (he' : Approx M d A B y t) :
    |(6*d)^6*A^5*(y*s-x*t)^6-B^6*(y/x-x/y)^6| * x ≤ M^30*(y/x)^6 := by
  have h₁ : 1≤M := by linarith
  have hx₀ : 0<x := lt_of_lt_of_le (by positivity) hx
  have hy₀ := hx₀.trans_le hy
  let a := A^(((6:ℕ):ℝ)⁻¹)
  have ha₀ : a^6=A := Real.rpow_inv_natCast_pow (by linarith) (by decide)
  have ha₁ : 1≤a := by
    unfold a
    exact Real.one_le_rpow ha (by positivity)
  have ha₂ : a≤M := (le_self_pow₀ ha₁ (by decide : 6≠0)).trans (ha₀.le.trans ha')
  have hx₂ := (pow_le_pow_right₀ h₁ (by decide : 2≤20)).trans hx
  rw [←ha₀] at he he'
  let K := 6*d*a^5
  let u := K*(y*s-x*t)
  let v := B*(y/x-x/y)
  have h₂ : |u-v| * x ≤ 2*M^12*(y/x) :=
    combine hx₀ hy (linearize hm hx₂ hd hd' ha₁ ha₂ hs hb he)
      (linearize hm (hx₂.trans hy) hd hd' ha₁ ha₂ ht hb he')
  have h₃ : |v| ≤ M*(y/x) := by
    have h₄ : 0≤y/x-x/y := sub_nonneg.mpr (by rw [div_le_div_iff₀ hy₀ hx₀];gcongr)
    unfold v
    rw [abs_mul,abs_of_nonneg h₄]
    exact mul_le_mul hb (sub_le_self _ (by positivity)) h₄ (by positivity)
  have h₄ : |u-v| ≤ y/x := by
    have h₅ : 2*M^12 ≤ M^20 := calc
      _ ≤ M^8*M^12 := by gcongr;linarith only [hm,le_self_pow₀ h₁ (by decide : 8≠0)]
      _ = _ := by ring
    apply le_of_mul_le_mul_right _ hx₀
    rw [mul_comm (y/x) x]
    exact h₂.trans (mul_le_mul_of_nonneg_right (h₅.trans hx) (by positivity))
  have h₅ : |u|+|v| ≤ 3*M*(y/x) := by
    linarith only [abs_sub_abs_le_abs_sub u v,h₃,h₄,
      le_mul_of_one_le_left (by positivity : 0≤y/x) h₁]
  have h₆ := norm_error hx₀ h₂
  have h₇ : (6*d)^6*A^5*(y*s-x*t)^6=u^6 := by
    unfold u K
    rw [←ha₀]
    ring
  rw [h₇,←mul_pow]
  apply h₆.trans
  calc
    _ ≤ 6*(3*M*(y/x))^5*(2*M^12*(y/x)) := by gcongr
    _ = 2916*M^17*(y/x)^6 := by ring
    _ ≤ M^13*M^17*(y/x)^6 := by
      gcongr
      nlinarith only [hm,pow_le_pow_right₀ h₁ (by decide : 2≤13)]
    _ = _ := by ring

end A211384ABC.UpperSlope
