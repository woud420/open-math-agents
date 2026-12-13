import A211384ABCPellTinyNorm

/-!
# A second congruence from the half-index

The height estimate provides a small D such that H²−1 divides
D(H(X+Y)+1). Reducing first by H²−1 yields w, then by K+d yields
a quadratic in w. Neither step divides by a residue.
-/

namespace A211384ABC.Tiny

set_option maxHeartbeats 2600000
variable {H R E F X Y K D d w : ℤ}

def S (K R : ℤ) := 2*K^2+2*K*R-R
def T (K R : ℤ) := 2*K^3-2*K^2+R

theorem first_normalized (hx : X=Y+1)
    (hr : X*R=K^3*H-K^2*(H+1)+(1-K)*R)
    (hd : H^2-1 ∣ D*(H*(X+Y)+1)) :
    ∃ w : ℤ, w*(H^2-1)=D*(H*S K R-T K R) := by
  obtain ⟨z,hz⟩ := hd
  refine ⟨2*D*K^2*(K-1)-z*R, ?_⟩
  unfold S T
  linear_combination D*H*R*hx-2*D*H*hr+R*hz

theorem first (hx : X=Y+1) (hy : Y=K*F) (he : E=F+1)
    (hr : E*R+K*(H+1)=H*K^2)
    (hd : H^2-1 ∣ D*(H*(X+Y)+1)) :
    ∃ w : ℤ, w*(H^2-1)=D*(H*S K R-T K R) := by
  apply first_normalized hx _ hd
  linear_combination R*hx + R*hy-K*R*he+K*hr

private theorem piece {u v s t f L : ℤ}
    (ht : w*(H^2-1)=D*(H*s-t)+(K+d)*L)
    (hf : u*s-v*t=-(u+v)*f) :
    (u+v)*((u-v)*w+v*D*f) =
      (u-v*H)*((u+v*H)*w-v*D*s)+(K+d)*(v^2*L) := by
  linear_combination v^2*ht + v*D*hf

private theorem reduce {a b x y L M N : ℤ}
    (ha : a=x*L+(K+d)*M) (hb : b=y*N+(K+d)*H)
    (hd : K+d ∣ x*y) : K+d ∣ a*b := by
  obtain ⟨t,ht⟩ := hd
  refine ⟨t*L*N+M*b+x*L*H, ?_⟩
  linear_combination b*ha+x*L*hb+L*N*ht

theorem second (hw : w*(H^2-1)=D*(H*S K R-T K R))
    (hp : K+d ∣ (R-H*d^2)*(R-H*d^2-d*(H+1))) :
    K+d ∣ (R+d^2)^2*((R-d^2)*w+d^2*D*f R d)*((R-d*(d+2))*w+d*(d+1)*D*g R d) := by
  let s := 2*d^2-(2*d+1)*R
  let t := R-2*d^2*(d+1)
  let L := 2*D*(H*(K-d+R)-(K^2-K*d+d^2-K+d))
  have ht : w*(H^2-1)=D*(H*s-t)+(K+d)*L := by
    unfold s t L
    unfold S T at hw
    linear_combination hw
  have h₁ : R*s-d^2*t=-(R+d^2)*f R d := by unfold s t f; ring
  have h₂ : (R-d)*s-d*(d+1)*t=-(R-d+d*(d+1))*g R d := by unfold s t g; ring
  have h₃ := piece ht h₁
  have h₄ := piece ht h₂
  rw [show R-d+d*(d+1)=R+d^2 by ring,show R-d-d*(d+1)=R-d*(d+2) by ring] at h₄
  rw [show R-H*d^2=R-d^2*H by ring,show R-d^2*H-d*(H+1)=R-d-d*(d+1)*H by ring] at hp
  convert reduce h₃ h₄ hp using 1
  ring

theorem quotient (h : K+d ∣ (R+d^2)^2*((R-d^2)*w+d^2*D*f R d)*
    ((R-d*(d+2))*w+d*(d+1)*D*g R d)) :
    ∃ j : ℤ, j*(K+d)=(R+d^2)^2*(α R d*w^2+β R d*D*w+γ R d*D^2) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j, ?_⟩
  rw [mul_comm j,← hj]
  unfold α β γ
  ring

end A211384ABC.Tiny

#print axioms A211384ABC.Tiny.first
#print axioms A211384ABC.Tiny.second
