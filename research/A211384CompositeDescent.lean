import A211384CompositeCofactor

/-!
# Two smaller integer quotients at the mixed cofactor

Write H=16Y²+8Y+1. We have Kb=H−k and K divides cY(4Y+5),
so K divides c(12Y+k−1). Put ℓK=c(12Y+k−1), t=4ℓD−3ck.
The equation for t gives the quotient
    jY=(k−1)(c(7k−4)+t).
Subtracting 28t from j cancels its leading term. Eliminating Y
between the two equations and reducing modulo k−36 now gives
a nonzero remainder involving only the small quotients.
-/

namespace A211384Composite
set_option maxHeartbeats 2600000
namespace Pell

variable {X Y K D k b c t j m : ℤ}

def first (Y k c t : ℤ) : Prop :=
  t*(16*Y^2+8*Y+1-k) = 4*c*(k^2+5*k-12)*Y+c*(k-1)*(7*k-4)

def second (Y k c t m : ℤ) : Prop :=
  m*(4*Y+7)=4*k*t-184*c*k+352*c-144*t

def third (Y k c t m : ℤ) : Prop :=
  (m+28*t)*Y=(k-1)*(c*(7*k-4)+t)

theorem reduce (hK : K*b+k=16*Y^2+8*Y+1)
    (hb : b*D+1=k*(Y+1)) (hd : K∣Y*(4*Y+5)*c) :
    ∃ t m : ℤ, first Y k c t ∧ second Y k c t m ∧ third Y k c t m := by
  obtain ⟨e,he⟩ := hd
  let l := 4*e-b*c
  have hl : l*K=c*(12*Y+k-1) := by
    unfold l
    linear_combination -4*he-c*hK
  let t := 4*l*D-3*c*k
  have ht : first Y k c t := by
    unfold first t
    linear_combination -4*l*D*hK + 4*b*D*hl + 4*c*(12*Y+k-1)*hb
  let m := 16*t*Y-20*t-4*c*(k^2+5*k-12)
  have hm : third Y k c t m := by
    unfold third m
    exact (by unfold first at ht;linear_combination ht)
  have hm' : second Y k c t m := by
    unfold second m
    unfold first at ht
    linear_combination 4*ht
  exact ⟨t,m,ht,hm',hm⟩

theorem resultant (h₂ : second Y k c t m) (h₃ : third Y k c t m) :
    k-36∣7*m^2+336*m*t+40992*m*c+175616*c*t := by
  unfold second at h₂
  unfold third at h₃
  have he : 4*m*(k-1)*(c*(7*k-4)+t)+7*m*(m+28*t)
      =(4*k*t-184*c*k+352*c-144*t)*(m+28*t) := by
    linear_combination (m+28*t)*h₂ - 4*m*h₃
  refine ⟨112*t^2-5152*c*t-28*m*c*k-1148*m*c,?_⟩
  linear_combination he

end Pell
end A211384Composite

#print axioms A211384Composite.Pell.resultant
