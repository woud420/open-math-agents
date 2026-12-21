import A211384Track22FiniteGreedyOriginWideTallSparse

/-!
# A comparison at every proper least common multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_pay_pair (h : Prior n) (hx : 0<x) (hy : 0<y)
    (hg : 1<Nat.gcd x y) (hn : Nat.lcm x y<n) :
    a x*a y≤a (Nat.lcm x y)*a (Nat.gcd x y) := by
  let g := Nat.gcd x y
  let u := x/g
  let v := y/g
  have h₁ : u*g=x := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have h₂ : v*g=y := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have h₃ : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left y hx)
  have h₄ : Nat.lcm x y=u*(v*g) := by
    conv_lhs => rw [←h₁,←h₂]
    rw [Nat.lcm_mul_right,h₃.lcm_eq_mul,Nat.mul_assoc]
  have h₅ : ¬2∣u ∨ ¬2∣v := by
    by_contra! he
    have h₆ := Nat.dvd_gcd he.1 he.2
    rw [h₃.gcd_eq_one] at h₆
    omega
  have h₆ := h.product (Nat.pos_of_mul_pos_right (show 0<u*g by omega))
    (Nat.pos_of_mul_pos_right (show 0<v*g by omega)) hg h₅ (lt_of_eq_of_lt h₄.symm hn)
  rwa [←h₄,h₁,h₂] at h₆

theorem origin_pay_common (hx : 0<x) (hy : 0<y) (hxy : ¬x∣y) (hyx : ¬y∣x)
    (hu : u∣multiplier x) (hv : u∣multiplier y) :
    u*a (Nat.gcd x y)∣Nat.gcd (a x) (a y) := by
  have h₁ := Nat.gcd_dvd_left x y
  have h₂ := Nat.gcd_dvd_right x y
  have hg := Nat.gcd_pos_of_pos_left y hx
  have h₃ : Nat.gcd x y<x := lt_of_le_of_ne (Nat.le_of_dvd hx h₁)
    (fun he=>hxy (he ▸ h₂))
  have h₄ : Nat.gcd x y<y := lt_of_le_of_ne (Nat.le_of_dvd hy h₂)
    (fun he=>hyx (he ▸ h₁))
  have h₅ := (part_spec x x (modulus x)).mp (Nat.dvd_refl _)
  have h₆ := (part_spec y y (modulus y)).mp (Nat.dvd_refl _)
  rw [←multiplier_eq hx,←multiplier_eq hy]
  exact Nat.dvd_gcd (Nat.mul_dvd_mul hu (h₅ _ hg h₃ h₁)) (Nat.mul_dvd_mul hv (h₆ _ hg h₄ h₂))

theorem Prior.origin_pay_joint (h : Prior n) (hx : 0<x) (hy : 0<y)
    (hg : 1<Nat.gcd x y) (hn : Nat.lcm x y<n) (hxy : ¬x∣y) (hyx : ¬y∣x)
    (hu : u∣multiplier x) (hv : u∣multiplier y) :
    u*Nat.lcm (a x) (a y)≤a (Nat.lcm x y) := by
  apply Nat.le_of_mul_le_mul_right _ (positive (show 0<Nat.gcd x y by omega))
  rw [Nat.mul_right_comm]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (positive hx)) (origin_pay_common hx hy hxy hyx hu hv)))
  rw [Nat.gcd_mul_lcm]
  exact h.origin_pay_pair hx hy hg hn

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_pay_pair
#print axioms A211384Rounding.origin_pay_common
#print axioms A211384Rounding.Prior.origin_pay_joint
