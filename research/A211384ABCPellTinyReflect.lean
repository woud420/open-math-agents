import A211384ABCPellTinyBound
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# A rational-root obstruction for arbitrary shifts

Write K=az²+bz+c. If the discriminant is a polynomial square, the
half-difference W of S and its square root has form
  W=z(K+u)+(K+v)/(2a).
Reducing W(S−W)−zT+z² modulo az²+bz+c−K gives zZ(K)+N(K)/a.
Evaluating Z,N at K+u=±1 forces a rational root of a monic cubic
or an inconsistent pair of linear identities.
-/

namespace A211384ABC.Tiny

set_option maxHeartbeats 2400000

open Polynomial

private theorem rootless {R : ℤ} (hr : 0<R) (k : ℚ) :
    k^3-2*k^2-R*k+R≠0 := by
  intro h
  let P : ℤ[X] := X^3-(2*X^2+C R*X-C R)
  have hm : P.Monic := by
    apply monic_X_pow_sub
    compute_degree!
  have he : aeval k P=0 := by
    simp [P,show aeval k (2:ℤ[X])=2 by rw [show (2:ℤ[X])=C 2 by norm_num,aeval_C];norm_num]
    linear_combination h
  obtain ⟨x,hx,_⟩ := exists_integer_of_is_root_of_monic hm he
  simp only [hx,algebraMap_int_eq,Int.coe_castRingHom] at h
  have h' : x^3-2*x^2-R*x+R=0 := by exact_mod_cast h
  have hd : x-1∣(1:ℤ) := ⟨x^2-x-R-1,by linear_combination -h'⟩
  have h₀ := Int.natAbs_le_of_dvd_ne_zero hd (by decide)
  have hx' : x=0 ∨ x=1 ∨ x=2 := by omega
  clear hd h₀
  rcases hx' with rfl|rfl|rfl <;> norm_num at h' <;> omega

private def Z (R r b u v k : ℚ) :=
  (k+u)*(2*k^2+2*k*R-R-(k+v)*r)+b*r*(k+u)^2-2*k^3+2*k^2-R-b*r

private def N (R r c u v k : ℚ) :=
  (k+v)*(2*k^2+2*k*R-R-(k+v)*r/2)/2-(k-c)*((k+u)^2-1)

private theorem obstruction {R : ℤ} (hr : 0<R) (r b c u v : ℚ)
    (hz : ∀ k : ℚ, Z R r b u v k=0) (hn : ∀ k : ℚ, N R r c u v k=0) : False := by
  let x := -1-u
  let y := 1-u
  have hx : x+v=0 := by
    apply (mul_eq_zero.mp (show (x+v)*(x^3-2*x^2-R*x+R)=0 by
      have h₁ := hz x
      have h₂ := hn x
      unfold Z at h₁
      unfold N at h₂
      unfold x at *
      linear_combination -(x+v)/2*h₁-2*h₂)).resolve_right (rootless hr x)
  have hy : y=0 := by
    have h₁ := hz y
    have h₂ := hn y
    unfold Z at h₁
    unfold N at h₂
    have h₃ : (y+v)*y*(y^2+R)=0 := by
      unfold y at *
      linear_combination -(y+v)/2*h₁+2*h₂
    have h₄ : y+v=2 := by unfold x y at *; linarith only [hx]
    rw [h₄] at h₃
    have h₅ : 0<y^2+(R:ℚ) := by positivity
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_right h₅.ne')).resolve_left (by decide)
  have hu : u=1 := by unfold y at hy; linarith only [hy]
  have hv : v=2 := by unfold x at hx; linarith only [hx,hu]
  subst u v
  have h₁ := hz 0
  have h₂ := hz 1
  have h₃ := hz 2
  unfold Z at h₁ h₂ h₃
  have : 0<(R:ℚ) := by positivity
  linarith only [h₁,h₂,h₃,this]


private def U (R a b j : ℚ) := (j-b)/(2*a)-R-1
private def V (R a b c j : ℚ) := -c/j-3*R-2+(5*j-4*b)/(4*a)

private theorem reduceZ {R a b c j : ℤ} (ha : a≠0) (hj : j≠0)
    (k : ℚ) :
    8*a^3*(j:ℚ)*Z R (j/a) (b/j) (U R a b j) (V R a b c j) k =
      2*a*(j*k-c)*(p₃ R a b c j:ℤ)+p₁ R a b c j-
        b*((p₂ R a b c j:ℤ)-2*b*p₃ R a b c j) := by
  unfold Z U V p₃ p₂ p₁
  push_cast
  field_simp
  ring

private theorem reduceN {R a b c j : ℤ} (ha : a≠0) (hj : j≠0)
    (k : ℚ) :
    64*a^3*(j:ℚ)^2*N R (j/a) (c/j) (U R a b j) (V R a b c j) k =
      p₀ R a b c j+8*a*(j*k-c)*((p₂ R a b c j:ℤ)-2*b*p₃ R a b c j) := by
  unfold N U V p₃ p₂ p₀
  push_cast
  field_simp
  ring

theorem residual_impossible {R a b c j : ℤ} (hr : 0<R) (ha : a≠0) (hj : j≠0)
    (h₃ : p₃ R a b c j=0) (h₂ : p₂ R a b c j=0)
    (h₁ : p₁ R a b c j=0) (h₀ : p₀ R a b c j=0) : False := by
  apply obstruction hr (j/a) (b/j) (c/j) (U R a b j) (V R a b c j)
  · intro k
    have h := reduceZ (R:=R) (b:=b) (c:=c) ha hj k
    rw [h₃,h₂,h₁] at h
    apply mul_left_cancel₀ (show 8*a^3*(j:ℚ)≠0 by positivity)
    simpa using h
  intro k
  have h := reduceN (R:=R) (b:=b) (c:=c) ha hj k
  rw [h₃,h₂,h₀] at h
  apply mul_left_cancel₀ (show 64*a^3*(j:ℚ)^2≠0 by positivity)
  simpa using h

theorem no_quadratic {R a b c j w D K U M : ℤ}
    (hM : 65536≤M) (hw : M^25<w) (hk : w^2≤M*K) (hu : K^2≤U)
    (hr : 0<R) (hR : |R|≤M) (ha : |a|≤M) (hb : |b|≤M) (hc : |c|≤M)
    (hj : |j|≤M) (hD : |D|≤M) (hj' : j≠0) (hD' : 0<D) (ha' : a≠0)
    (hk' : j*D^2*K=a*w^2+b*D*w+c*D^2)
    (hu' : U^2=D^2*(2*K^2+2*K*R-R)^2-4*D*w*(2*K^3-2*K^2+R)+4*w^2) :
    False := by
  obtain ⟨h₃,h₂,h₁,h₀⟩ := all_zero hM hw hk hu hR ha hb hc hj hD hj' hD' ha' hk' hu'
  exact residual_impossible hr ha' hj' h₃ h₂ h₁ h₀

end A211384ABC.Tiny

#print axioms A211384ABC.Tiny.no_quadratic
