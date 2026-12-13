import Mathlib.Tactic

/-!
# The singular quadratic cannot make the cubic tests singular

After clearing the discriminant relation, the first obstruction has
strictly positive coefficients. The second would imply a rational
root of a monic quintic with no roots modulo three.
-/

namespace A211384ABC.DivGap

set_option maxHeartbeats 1800000

private def obstruct (R s : ℤ) := -R^5+2*R^4*s+4*R^3*s^2-4*R^2*s^3-7*R*s^4+2*s^5

private theorem no_zero {R s : ℤ} (hr : 0<R) (hs : 0<s) :
    obstruct R s≠0 := by
  intro h
  have h₁ := congrArg (fun x : ℤ => (x : ZMod 3)) h
  unfold obstruct at h₁
  push_cast at h₁
  have h₂ : ∀ x y : ZMod 3, -x^5+2*x^4*y+4*x^3*y^2-4*x^2*y^3-7*x*y^4+2*y^5=0 →
      x=0 ∧ y=0 := by decide
  obtain ⟨h₃,h₄⟩ := h₂ R s h₁
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd R 3).mp h₃
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mp h₄
  norm_num at ha hb
  apply no_zero (by omega : 0<a) (by omega : 0<b)
  rw [ha,hb,show obstruct (3*a) (3*b)=243*obstruct a b by unfold obstruct;ring] at h
  omega
termination_by s.natAbs
decreasing_by exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)

theorem disc {R s D j : ℤ} (hr : 0<R) (hs : 0<s) (hd : 0<D)
    (he : (-2*D*(s+R))^2-4*(2*D*s)*(-j)=0) :
    4*(D*R+2*D*s-j)^3+27*(-2*D*s)*j^2 ≠ 0 ∧
      (-2*D*s)*s^3+(D*R+2*D*s-j)*s*(R-s)^2+j*(R-s)^3≠0 := by
  have h : 2*s*j = -D*(s+R)^2 := by
    apply mul_left_cancel₀ (by positivity : 4*D ≠ 0)
    linear_combination he
  constructor
  · have h₁ : 2*s^3*(4*(D*R+2*D*s-j)^3+27*(-2*D*s)*j^2)=
        (2*s*(D*R+2*D*s)-2*s*j)^3-27*D*s^2*(2*s*j)^2 := by ring
    rw [h,show (2*s*(D*R+2*D*s) - -D*(s+R)^2)^3 - 27*D*s^2*(-D*(s+R)^2)^2 =
      D^3*(R^6+12*R^5*s+36*R^4*s^2+76*R^3*s^3+153*R^2*s^4+192*R*s^5+98*s^6) by ring] at h₁
    intro h₂
    rw [h₂,mul_zero] at h₁
    exact (by positivity : 0<D^3*(R^6+12*R^5*s+36*R^4*s^2+76*R^3*s^3+153*R^2*s^4+
      192*R*s^5+98*s^6)).ne h₁
  intro h₁
  apply mul_ne_zero hd.ne' (no_zero hr hs)
  unfold obstruct
  linear_combination 2*s*h₁ - ((R-s)^3-s*(R-s)^2)*h

end A211384ABC.DivGap

#print axioms A211384ABC.DivGap.disc
