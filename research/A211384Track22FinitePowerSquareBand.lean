import A211384Track22FinitePowerBandSupport

/-!
# Common obstruction at the even endpoint

Write p−1=mj. The quotients Q_m on [jp,j(p+1)] are
nonincreasing if the final interval at p² has width a(p).
At even m the terminal quotient is a multiple of
Q₂((p²−1)/2), which divides XH+1. Thus a constant quotient
at even one of these scales forces Q₂((p²−1)/2) to divide H+1.
-/

namespace A211384Rounding.PowerLoss

variable {m j p h q : ℕ}

def endDouble (p : ℕ) := Q 2 (((p-1)*(p+1))/2)

structure FinalBand (p h : ℕ) : Prop where
  prime : p.Prime
  large : 3 ≤ p
  left : a ((p-1)*p) = a (p-1)*(a p*h)
  right : a ((p-1)*(p+1)) = a (p-1)*(a p*h+1)

theorem exact_band (hp : p.Prime) (hp₃ : 3 ≤ p) (he : a (p^2) = a p^2) :
    FinalBand p 1 := by
  obtain ⟨h₁,h₂⟩ := square_endpoints hp hp₃ he
  exact ⟨hp,hp₃,by rwa [Nat.mul_one],by rwa [Nat.mul_one]⟩

theorem FinalBand.width (b : FinalBand p h) :
    a ((p-1)*(p+1))-a ((p-1)*p) = a (p-1) := by
  rw [b.left,b.right,Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel_left]

theorem FinalBand.right_factor (b : FinalBand p h) :
    endDouble p ∣ a p*h+1 := by
  have hp₃ := b.large
  obtain ⟨k,hk⟩ := orbit_even_pred (prime_iff.mpr b.prime) hp₃
  have hk' : p+1=2*(k+1) := by omega
  have h₁ := divides (Nat.dvd_mul_right (p-1) (k+1))
  obtain ⟨u,hu⟩ := h₁
  apply Nat.dvd_of_mul_dvd_mul_left (positive (show 0 < p-1 by omega))
  refine ⟨u,?_⟩
  have hh : (p-1)*(p+1) = 2*((p-1)*(k+1)) := by rw [hk',Nat.mul_left_comm]
  rw [← b.right,Nat.mul_assoc,Nat.mul_left_comm _ (endDouble p),← hu]
  unfold endDouble
  rw [hh,Nat.mul_div_cancel_left _ (by decide : 0 < 2),quot]

theorem FinalBand.missing (b : FinalBand p h) (hf : ¬ endDouble p ∣ h+1) :
    ¬ endDouble p ∣ a ((p-1)*(p+1))-a ((p-1)*p) := by
  rw [b.width]
  intro hd
  have hh := b.right_factor
  rw [prime_step (prime_iff.mpr b.prime) b.large,Nat.add_mul,Nat.one_mul,
    Nat.add_assoc] at hh
  exact hf ((Nat.dvd_add_right (dvd_mul_of_dvd_left hd h)).mp hh)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.FinalBand.missing
