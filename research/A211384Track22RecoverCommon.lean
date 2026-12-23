import A211384Track22RecoverPositive

/-!
# Descent by the common part of the half and third indices
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem gap_factor (hx : 5 ≤ x) (hr : 2*r=x-1) (hk : 3*k=x-1)
    (hp : (r+1).Prime) (ht : Q 2 r=(t+1)*a (r+1)+3)
    (hg : a (x+2)=a (x-1)+4) (hu : a r = c*u) :
    a (k+1) ∣ (t+1)*(c*u)*(c*u+1)+3*(c*u)+4 ∧
      a (x+2) = (t+1)*(c*u)*(c*u+1)+3*(c*u)+4 := by
  have hh := prime_step (prime_iff.mpr hp) (by omega)
  rw [Nat.add_sub_cancel] at hh
  have he : a (x+2) = (t+1)*(c*u)*(c*u+1)+3*(c*u)+4 := by
    rw [hg,←hr,←quot 2 r,ht,hh,hu]
    ring
  rw [←he]
  exact ⟨divides ⟨3,by omega⟩,rfl⟩

theorem half_fall (hx : 5 ≤ x) (hr : 2*r=x-1) (hk : 3*k=x-1)
    (hp : (r+1).Prime) (ht : Q 2 r=(t+1)*a (r+1)+3)
    (hg : a (x+2)=a (x-1)+4) (hu : a r = c*u) (hv : a k = c*v)
    (hs : (t+1)*((a (k+1)-a k)*u)^2 < a (k+1)) :
    a (k+1)=a k+1 ∧ a r=2*a k ∧ t=0 ∧ a (x+2)=4*a (k+1)^2 := by
  have hh := strict_index (show k < r by omega)
  obtain ⟨h₁,h₂⟩ := gap_factor hx hr hk hp ht hg hu
  have h₃ := increases k
  have h₄ := Nat.lt_of_mul_lt_mul_left (by omega : c*v<c*u)
  obtain ⟨h₅,h₆,h₇,h₈⟩ := square_small h₄ (by omega : 0 < a (k+1)-a k)
    (by omega : a (k+1)=c*v+(a (k+1)-a k)) h₁ hs
  refine ⟨by omega,?_,h₇,h₂.trans h₈⟩
  rw [hu,hv,h₆]
  ring

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.gap_factor
#print axioms A211384Rounding.LastFall.half_fall
