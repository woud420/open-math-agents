import A211384ABCPellNorm5

/-!
# Descending the second root to a quadratic

Write C=d+1, U=CH+1, t=K(K+d)/U and dY=t(HK−U). The critical
congruence gives a small integer w modulo H²−1. Reducing the
resulting equality modulo U, then multiplying by U, gives a
congruence modulo U². Two different shifts of the left side
now multiply to a multiple of U². The small quotient e gives
a second polynomial in K modulo H−1.
-/

namespace A211384ABC.Critical

set_option maxHeartbeats 2400000

variable {K E F H d D C U X Y t w x A B e a b : ℤ}

theorem critical_variables (hc : C=d+1) (hu : U=C*H+1)
    (he : E=F+1) (hx : X=Y+1) (hy : Y=K*F)
    (hr : E*(d*U)+K*(H+1)=H*K^2)
    (hm : H^2-1 ∣ D*(H*(X+Y)+1)) :
    ∃ t w : ℤ, U*t=K*(K+d) ∧ d*Y=t*(H*K-U) ∧
      w*(H^2-1)=D*(2*t*(K-C-H)+d*(H+1)) := by
  obtain ⟨y,hy'⟩ := hm
  let t := K*(K+d)-C*(d*E+K)
  have ht : U*t=K*(K+d) := by
    unfold t
    rw [hu,hc] at hr ⊢
    linear_combination -(d+1)*hr
  have h₁ : H*t=d*E+K := by
    unfold t
    rw [hu,hc] at hr
    rw [hc]
    linear_combination -hr
  have h₂ : d*Y=t*(H*K-U) := by
    rw [hy]
    linear_combination -K*h₁+ht-K*d*he
  refine ⟨t,d*y-2*D*t*(K-C),ht,h₂,?_⟩
  rw [hx] at hy'
  rw [hu] at h₂
  linear_combination -d*hy'+2*D*H*h₂

theorem critical_mod_cubic (hc : C=d+1) (hu : U=C*H+1)
    (he : E=F+1) (hx : X=Y+1) (hy : Y=K*F)
    (hr : E*(d*U)+K*(H+1)=H*K^2)
    (hm : H-1 ∣ 2*D*X) :
    H-1 ∣ 2*D*cc (d*(d+2)) K := by
  have h₀ : cc (d*(d+2)) K = d*U*X+(H-1)*(K^2-K^3+d*C*K-d*C) := by
    unfold cc
    rw [hx,hy,hu,hc]
    rw [he,hu,hc] at hr
    linear_combination -K*hr
  rw [h₀,mul_add,mul_left_comm (2*D) (d*U)]
  exact dvd_add (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_right (dvd_mul_right ..) _)

private theorem reduction (hc : C=d+1) (hu : U=C*H+1)
    (hw : w*(H^2-1)=D*(2*t*(K-C-H)+d*(H+1)))
    (hx : x=d*(d+2)*w+D*d^2*C)
    (ha : A=2*D*C*d*(d+2)) (hb : B=2*D*C^2) :
    x=(A-B*K)*t+U*((U-2)*w+D*(2*C*t-d*C)) := by
  rw [hx,ha,hb,hu,hc]
  rw [hc] at hw
  linear_combination -(d+1)^2*hw

private theorem transfer (ht : U*t=K*(K+d))
    (hx : x=(A-B*K)*t+U*w)
    (ha : a=A*d) (hb : b=d*(A+B*d)) :
    ∃ e : ℤ, e*U^2=(x*U-a*K)*(x*U+b*(K+d)) := by
  let l := A-B*K-B*d
  let r := A-B*K+B*d
  have h₀ : x*U-a*K=K^2*l+U^2*w := by
    unfold l
    rw [hx,ha]
    linear_combination (A-B*K)*ht
  have h₁ : x*U+b*(K+d)=(K+d)^2*r+U^2*w := by
    unfold r
    rw [hx,hb]
    linear_combination (A-B*K)*ht
  refine ⟨t^2*l*r+w*(K^2*l+(K+d)^2*r+U^2*w),?_⟩
  rw [h₀,h₁]
  linear_combination (U*t+K*(K+d))*l*r*ht

theorem critical_mod_quad (hc : C=d+1) (hu : U=C*H+1)
    (ht : U*t=K*(K+d))
    (hw : w*(H^2-1)=D*(2*t*(K-C-H)+d*(H+1)))
    (hx : x=d*(d+2)*w+D*d^2*C)
    (ha : A=2*D*C*d*(d+2)) (hb : B=2*D*C^2)
    (ha' : a=A*d) (hb' : b=d*(A+B*d)) :
    ∃ e : ℤ, e*U^2=(x*U-a*K)*(x*U+b*(K+d)) ∧
      H-1 ∣ quad (-a*b) (x*(d+2)*(b-a)-a*b*d)
        (x*(d+2)*(x*(d+2)+b*d)-e*(d+2)^2) K := by
  obtain ⟨e,he⟩ := transfer ht (reduction hc hu hw hx ha hb) ha' hb'
  refine ⟨e,he,-C*((x^2-e)*(U+(d+2))+x*(b*(K+d)-a*K)),?_⟩
  unfold quad
  rw [hu,hc] at he ⊢
  linear_combination -he

end A211384ABC.Critical

#print axioms A211384ABC.Critical.critical_mod_quad
