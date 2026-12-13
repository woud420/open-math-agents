import Mathlib.Tactic

/-!
# Second differences of the quotient of a multiple

Let x<y<z<t and let x u, y v, z s, t r increase in a window
of width W bounded above by A. The first and last increments y−x
and t−z are small. Compare (u−v)/(y−x) and (s−r)/(t−z).
If the cross-products differ, integrality costs a cubic factor.
If they agree, the common slope bounds A in terms of the width.
-/

namespace A211384Wide
set_option maxHeartbeats 2200000

theorem errors {x y u v A W : ℤ}
    (hx : 0<x) (hy : x<y) (h₀ : A≤x*u+W) (h₁ : x*u≤y*v)
    (h₂ : y*v≤A) :
    0 ≤ A*(y-x) - x*y*(u-v) ∧ A*(y-x) - x*y*(u-v) ≤ y*W := by
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hy.le),
      mul_nonneg (sub_nonneg.mpr h₁) (show 0≤y by omega)]
  linarith only [mul_le_mul_of_nonneg_right h₀ (show 0≤y by omega),
    mul_le_mul_of_nonneg_left h₂ hx.le]

private theorem equal_drops {x y z t d f A W D F P Q : ℤ}
    (hx : 0<x) (hy : x<y) (hz : y<z) (ht : z<t)
    (hd : 0<d) (hf : 0<f) (hW : 0<W) (hF : 0≤F)
    (h₀ : A*d=x*y*D+P) (h₁ : A*f=z*t*F+Q)
    (hp : P≤y*W) (hq : 0≤Q) (hq' : Q≤t*W)
    (h : D*f=F*d) :
    A≤2*W*t^2 := by
  have h₂ : d*F*(z*t-x*y) + d*Q=f*P := by
    linear_combination f*h₀ - d*h₁ + x*y*h
  have h₃ : y ≤ z*t-x*y := by
    have h₀ := mul_le_mul_of_nonneg_right (show x+1≤z by omega) (show 0≤y by omega)
    have h₁ := mul_le_mul_of_nonneg_left (show y≤t by omega) (show 0≤z by omega)
    linarith
  have h₄ : F≤f*W := by
    apply le_of_mul_le_mul_right _ (show 0<y by omega)
    have h₄ := mul_le_mul (show F≤d*F by nlinarith) h₃ (by omega) (by positivity)
    linarith only [h₂,h₄,mul_nonneg hd.le hq,mul_le_mul_of_nonneg_left hp hf.le]
  apply le_of_mul_le_mul_right _ hf
  have h₅ : z*t*F≤t^2*(f*W) := mul_le_mul (by nlinarith) h₄ hF (sq_nonneg _)
  have h₆ : t*W≤t^2*(f*W) := mul_le_mul (by nlinarith) (by nlinarith) hW.le (sq_nonneg _)
  linarith only [h₁,hq',h₅,h₆]

theorem distinct_pair {x y z t d f A W D F P Q Z I : ℤ}
    (hx : 0<x) (hy : x<y) (hz : y<z) (ht : z<t)
    (hd : 0<d) (hf : 0<f) (hW : 0<W) (hA : 0<A) (hF : 0≤F)
    (h₀ : A*d=x*y*D+P) (h₁ : A*f=z*t*F+Q)
    (hp : 0≤P) (hp' : P≤y*W) (hq : 0≤Q) (hq' : Q≤t*W)
    (hd' : d≤Z) (hf' : f≤I) (hI : I≤Z) (hw : 4*Z*W<x) (h : D*f≠F*d) :
    x^3 ≤ 4*A*Z*I*(t-x) := by
  have hy₀ : 0<y := by omega
  have hz₀ : 0<z := by omega
  have ht₀ : 0<t := by omega
  have hZ : 0<Z := by omega
  have hI₀ : 0<I := by omega
  have h₂ : x*y*(D*f-F*d)=d*F*(z*t-x*y)+d*Q-f*P := by
    linear_combination -f*h₀ + d*h₁
  have h₃ : 0<z*t-x*y := sub_pos.mpr ((mul_lt_mul_of_pos_right
    (show x<z by omega) hy₀).trans (mul_lt_mul_of_pos_left (by omega) hz₀))
  have h₄ : F*d<D*f := by
    by_contra! he
    have h₄ := mul_le_mul_of_nonneg_left (show D*f-F*d≤-1 by omega)
      (show 0≤x*y by positivity)
    have h₅ := mul_le_mul_of_nonneg_left hp' hf.le
    have h₆ := mul_lt_mul_of_pos_right
      (show f*W<x by nlinarith) hy₀
    linarith only [h₂,h₄,h₅,h₆,mul_nonneg (mul_nonneg hd.le hF) h₃.le,mul_nonneg hd.le hq]
  have h₅ : x*y ≤ d*F*(z*t-x*y)+d*t*W := by
    have h₅ := mul_le_mul_of_nonneg_left (show 1≤D*f-F*d by omega)
      (show 0≤x*y by positivity)
    linarith only [h₂,h₅,mul_nonneg hf.le hp,mul_le_mul_of_nonneg_left hq' hd.le]
  by_cases h₆ : 2*x<t
  · have h₇ : 0<D := pos_of_mul_pos_left
      (lt_of_le_of_lt (mul_nonneg hF hd.le) h₄) hf.le
    have h₈ : x^2≤A*Z := by
      have h₈ := mul_le_mul (show x≤y by omega) (show 1≤D by omega) zero_le_one hy₀.le
      linarith only [h₀,mul_le_mul_of_nonneg_left h₈ hx.le,hp,mul_le_mul_of_nonneg_left hd' hA.le]
    have h₉ : x≤4*I*(t-x) := by nlinarith
    linarith only [mul_le_mul h₈ h₉ hx.le (by positivity)]
  have h₇ : 2*(d*t*W)≤x*y := by
    have h₇ := mul_le_mul (show 4*d*W≤x by nlinarith) hy.le hx.le hx.le
    have h₈ := mul_le_mul_of_nonneg_left (show t≤2*x by omega) (mul_pos hd hW).le
    linarith only [h₇,h₈]
  have h₈ : z*t-x*y≤2*t*(t-x) := by
    nlinarith [mul_le_mul_of_nonneg_left hz.le ht₀.le,
      mul_le_mul_of_nonneg_left ht.le ht₀.le]
  have h₉ : x*y≤4*d*F*t*(t-x) := by
    linarith only [h₅,h₇,mul_le_mul_of_nonneg_left h₈ (mul_nonneg hd.le hF)]
  have h₁₀ : z*t*F ≤ A*I := by linarith only [h₁,hq,mul_le_mul_of_nonneg_left hf' hA.le]
  have h₁₁ := mul_le_mul_of_nonneg_right (mul_le_mul hd' h₁₀ (by positivity) hZ.le)
    (show 0≤t-x by omega)
  have h₁₂ : x^3 ≤ x*y*z := by
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hy.le hx.le) (by omega) hx.le (by positivity)
  linarith only [h₁₁,h₁₂,mul_le_mul_of_nonneg_right h₉ hz₀.le]


theorem distinct_drops {x y z t d f A W D F P Q Z : ℤ}
    (hx : 0<x) (hy : x<y) (hz : y<z) (ht : z<t)
    (hd : 0<d) (hf : 0<f) (hW : 0<W) (hA : 0<A) (hF : 0≤F)
    (h₀ : A*d=x*y*D+P) (h₁ : A*f=z*t*F+Q)
    (hp : 0≤P) (hp' : P≤y*W) (hq : 0≤Q) (hq' : Q≤t*W)
    (hd' : d≤Z) (hf' : f≤Z) (hw : 4*Z*W<x) (h : D*f≠F*d) :
    x^3 ≤ 4*A*Z^2*(t-x) := by
  rw [sq Z,←mul_assoc (4*A)]
  exact distinct_pair hx hy hz ht hd hf hW hA hF h₀ h₁ hp hp' hq hq' hd' hf' le_rfl hw h

theorem curvature_int {x y z t u v s r A W Z : ℤ}
    (hx : 0<x) (hy : x<y) (hz : y<z) (ht : z<t)
    (hr : 0<r) (hW : 0<W)
    (h₀ : A≤x*u+W) (h₁ : x*u≤y*v) (h₂ : y*v≤z*s)
    (h₃ : z*s≤t*r) (h₄ : t*r≤A)
    (hd : y-x≤Z) (hf : t-z≤Z) :
    x≤4*Z*W ∨ A≤2*W*t^2 ∨ x^3 ≤ 4*A*Z^2*(t-x) := by
  by_cases hw : x≤4*Z*W
  · exact Or.inl hw
  right
  have hW' : 4*Z*W<x := lt_of_not_ge hw
  have hF : 0≤s-r := by
    by_contra! h
    have h₅ := mul_le_mul_of_nonneg_left (show s+1≤r by omega) (show 0≤z by omega)
    have h₆ := mul_lt_mul_of_pos_right ht hr
    have h₇ := mul_le_mul_of_nonneg_right (show 1≤4*Z by omega) hW.le
    linarith only [h₀,h₁,h₂,h₄,h₅,h₆,h₇,hW',hy,hz]
  have h₅ : 0<A := (mul_pos (show 0<t by omega) hr).trans_le h₄
  have h₆ := errors hx hy h₀ h₁ (h₂.trans (h₃.trans h₄))
  have h₇ := errors (by omega : 0<z) ht (show A≤z*s+W by omega) h₃ h₄
  by_cases h : (u-v)*(t-z)=(s-r)*(y-x)
  · exact Or.inl (equal_drops hx hy hz ht (sub_pos.mpr hy) (sub_pos.mpr ht) hW hF
      (by ring) (by ring) h₆.2 h₇.1 h₇.2 h)
  exact Or.inr (distinct_drops hx hy hz ht (sub_pos.mpr hy) (sub_pos.mpr ht) hW h₅ hF
    (by ring) (by ring) h₆.1 h₆.2 h₇.1 h₇.2 hd hf hW' h)

theorem curvature {x y z t u v s r A W Z : ℕ}
    (hx : 0<x) (hy : x<y) (hz : y<z) (ht : z<t)
    (hr : 0<r) (hW : 0<W)
    (h₀ : A≤x*u+W) (h₁ : x*u≤y*v) (h₂ : y*v≤z*s)
    (h₃ : z*s≤t*r) (h₄ : t*r≤A)
    (hd : y≤x+Z) (hf : t≤z+Z) :
    x≤4*Z*W ∨ A≤2*W*t^2 ∨ x^3 ≤ 4*A*Z^2*(t-x) := by
  have h := curvature_int (x:=↑x) (y:=↑y) (z:=↑z) (t:=↑t) (u:=↑u) (v:=↑v)
    (s:=↑s) (r:=↑r) (A:=↑A) (W:=↑W) (Z:=↑Z)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast h₀) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    (by exact_mod_cast h₃) (by exact_mod_cast h₄) (by omega) (by omega)
  rw [←Int.ofNat_sub (show x≤t by omega)] at h
  exact_mod_cast h

#print axioms curvature
end A211384Wide
