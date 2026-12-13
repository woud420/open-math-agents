import Mathlib

/-!
# An integer square gap for the fourth-power case

A quadratic in n comes from eliminating H in two congruences.
After scaling, the discriminant lies within a quadratic in w
of an explicit squared cubic in w.
-/

namespace A211384Bridge.Fourth
set_option maxHeartbeats 5000000

variable {H t w n z D k M : ℤ}

def main (w z D k : ℤ) :=
  z*(2*z+D^2)^2*w^3+(6*z^2+2*z*D^2-D^4)*k*w

def first (z D k : ℤ) :=
  k*(3*z^4+2*z^3*D^2-2*z^2*D^4-3*z*D^6-D^8)-z*D^4*(z+D^2)*(2*z+D^2)^2

def last (z D k : ℤ) :=
  k*(2*z+D^2)^2*(k*(z-D^2)-z*D^4)

theorem square (h : t^2-w^2=(D*t-n*w)*(H+1))
    (hz : z*H=(n-w)^2+D*t) (hk : k+z*w^2=D^2*(D*t-n*w)) :
    ∃ T : ℤ, T^2=(D^2*main w z D k)^2+4*D^4*k*(first z D k*w^2+last z D k) := by
  let c:=z*w^2+k
  let B:=c*(2*z+D^2)*w*D^2
  refine ⟨(2*z+D^2)*(2*D^4*k*n-B),?_⟩
  have hc : c=D^2*(D*t-n*w) := by rw [←hk,add_comm]
  have h₁ : z*(c+D^2*n*w)^2-D^2*c*(D^2*z+c+D^2*n*w+D^2*(n-w)^2)-z*D^6*w^2=0 := by
    rw [hc]
    linear_combination z*D^6*h + D^6*(D*t-n*w)*hz
  unfold B c main first last at *
  linear_combination -4*D^4*k*(2*z+D^2)^2*h₁

private theorem no_root (hd : 0<D) (hz : 0<z) :
    z^3+2*z^2*D^2-z*D^4-D^6≠0 := by
  lift D to ℕ using hd.le
  induction D using Nat.strong_induction_on generalizing z with
  | h D ih =>
    intro he
    have h₀ : ∀ x y : ZMod 2, x^3+2*x^2*y^2-x*y^4-y^6=0 → x=0 ∧ y=0 := by decide
    have h₁ := congrArg (fun x : ℤ => (x:ZMod 2)) he
    push_cast at h₁
    obtain ⟨h₂,h₃⟩ := h₀ _ _ h₁
    obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h₂
    obtain ⟨d,hd'⟩ := (ZMod.natCast_eq_zero_iff ..).mp h₃
    rw [hy,hd'] at he
    push_cast at he hy
    have h₄ : 2 ∣ y^3 := by
      refine ⟨-2*y^2*d^2+2*y*d^4+4*d^6,?_⟩
      linarith only [he]
    have h₅ : Prime (2:ℤ) := by norm_num
    obtain ⟨x,hx⟩ := h₅.dvd_of_dvd_pow h₄
    rw [hx] at hy he
    apply ih d (by omega) (z:=x) (by omega) (by omega)
    linarith only [he]

theorem nonzero (hd : 0<D) (hz : 0<z) (hk : k≠0) :
    first z D k≠0 ∨ last z D k≠0 := by
  by_contra! h
  have h₀ := h.2
  unfold last at h₀
  have h₁ := (mul_eq_zero.mp h₀).resolve_left
    (mul_ne_zero hk (by positivity))
  have h₂ := h.1
  unfold first at h₂
  apply no_root hd hz
  apply mul_left_cancel₀ (mul_ne_zero hz.ne' hk)
  rw [mul_zero]
  linear_combination -h₂ + (z+D^2)*(2*z+D^2)^2*h₁

end A211384Bridge.Fourth
