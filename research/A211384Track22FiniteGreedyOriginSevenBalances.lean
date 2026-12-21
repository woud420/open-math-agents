import A211384Track22FiniteGreedyOriginSevenSupport

/-!
# Retaining the two common values at the end of the packing
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_pack_balance (hx : 1<x) (hr : IsPrime r) :
    modulus (r*x) * (∏ s∈(r*x).primeFactors,rootPayment r 1 x s) ≤
      ∏ s∈(r*x).primeFactors,originPackAt (r*x) s := by
  have hh := rootCost_cover hr (by omega : 0<x) 1
  have hu : modulus (r*x)∣∏ s∈(r*x).primeFactors,rootCost r 1 x s := by
    by_contra hn
    obtain ⟨s,y,hs,hd,he⟩ := missing_modulus hn
    exact he (by simpa only [Nat.one_mul] using hh s y hs hd)
  have hf : 0<∏ s∈(r*x).primeFactors,rootCost r 1 x s := by
    apply Finset.prod_pos
    intro s hs
    have hh := positive (Nat.mul_pos (by decide : 0<1) (tie_mass_div hs).1)
    rw [←rootCost_eq hr (by omega) hs] at hh
    exact Nat.pos_of_mul_pos_right hh
  apply le_trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd hf hu))
  rw [←Finset.prod_mul_distrib]
  exact le_of_eq (Finset.prod_congr rfl (by
    intro s hs
    rw [rootCost_eq hr (by omega) hs,Nat.one_mul,originPackAt]))

theorem origin_pack_payment (hr : r≠7) :
    rootPayment 7 1 x r=originPackAt (7*x) (7*r) := by
  rw [rootPayment,if_neg hr,Nat.one_mul,originPackAt,
    ←Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (by decide : 0<7)]

theorem OriginSept.balance (o : OriginSept z 7 r s t u v w) :
    36*modulus z*(originPackAt z (7*r)*originPackAt z (7*s)*
      originPackAt z (7*t)*originPackAt z (7*u)) ≤
    originPackAt z 7*originPackAt z r*originPackAt z s*originPackAt z t*
      originPackAt z u*originPackAt z v*originPackAt z w := by
  obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
  subst z
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  have hx₁ := o.size.1
  have hh := origin_pack_balance (by omega : 1<x) (joint_orbit_factor o.fp).prime
  rw [o.hset] at hh
  repeat rw [Finset.prod_insert (by simp;omega)] at hh
  simp only [Finset.prod_singleton] at hh
  have he : rootPayment 7 1 x 7=1 := by simp [rootPayment]
  rw [he,Nat.one_mul] at hh
  repeat rw [origin_pack_payment (by omega)] at hh
  have hj : 36≤originPackAt (7*x) (7*v)*originPackAt (7*x) (7*w) := by
    have hl := o.size.2.1
    have hm := o.size.2.2
    unfold originPackAt
    rw [Nat.mul_comm 7 v, Nat.mul_comm 7 w, ←Nat.div_div_eq_div_mul, ←Nat.div_div_eq_div_mul]
    have h₇ := above (by omega : 1<7*x/v/7)
    exact le_trans (by omega : 36≤a (7*x/v/7)) (Nat.le_mul_of_pos_right _ (positive (by omega)))
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj))
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans hh (le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.origin_pack_balance
#print axioms A211384Rounding.origin_pack_payment
#print axioms A211384Rounding.OriginSept.balance
