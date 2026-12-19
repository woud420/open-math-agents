import A211384Track22PrimeSide

/-!
# Factoring a reduced denominator through any intermediate quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem residual_route (hu : 0<u) (hv : 0<v) :
    residual u w ∣ residual u v*residual v w := by
  have h₁ : u∣residual u v*v := (residual_spec hu).mp (Nat.dvd_refl _)
  have h₂ : v∣residual v w*w := (residual_spec hv).mp (Nat.dvd_refl _)
  apply (residual_spec hu).mpr
  rw [Nat.mul_assoc]
  exact Nat.dvd_trans h₁ (Nat.mul_dvd_mul_left _ h₂)

theorem residual_step (hu : 0<u) (hv : 0<v) (hd : u∣b*v) :
    residual u w ∣ b*residual v w :=
  Nat.dvd_trans (residual_route hu hv) (Nat.mul_dvd_mul_right ((residual_spec hu).mpr hd) _)

theorem denominator_split (hp : 0<p) (hq : 0<q) (hu : 0<u) (hx : 0<x) :
    lossDiv p q (u*x) ∣ Q u (p*x)*(lossDiv p q x*lossDiv p u (q*x)) := by
  have h₁ := q_pos hp (Nat.mul_pos hu hx)
  have h₂ := q_pos hp hx
  have h₃ := q_pos hp (Nat.mul_pos hq hx)
  have hd : Q p (u*x)∣Q u (p*x)*Q p x := by
    rw [←ratio_swap hx]
    exact Nat.dvd_mul_right ..
  unfold lossDiv
  rw [Nat.mul_left_comm q u]
  exact Nat.dvd_trans (residual_step h₁ h₂ hd)
    (Nat.mul_dvd_mul_left _ (residual_route h₂ h₃))

theorem SideSource.route (hs : SideSource p z t x u) (hp : 0<p) (hq : 0<q)
    (hd : t^k∣lossDiv p q z) : t^k ∣ lossDiv p q x*lossDiv p u (q*x) := by
  have hi := hs.larger
  apply (hs.clean.pow_left k).dvd_of_dvd_mul_left
  rw [hs.base] at hd
  exact Nat.dvd_trans hd (denominator_split hp hq (by omega) hs.positive)

theorem loss_decompose (hp : 0<p) (hq : 0<q) (hx : 0<x) :
    lossDiv p (q*u) x ∣ lossDiv p q x*lossDiv p u (q*x) := by
  unfold lossDiv
  rw [Nat.mul_comm q u,Nat.mul_assoc]
  exact residual_route (q_pos hp hx) (q_pos hp (Nat.mul_pos hq hx))

end A211384Rounding
#print axioms A211384Rounding.residual_route
#print axioms A211384Rounding.residual_step
#print axioms A211384Rounding.denominator_split
#print axioms A211384Rounding.SideSource.route
#print axioms A211384Rounding.loss_decompose
