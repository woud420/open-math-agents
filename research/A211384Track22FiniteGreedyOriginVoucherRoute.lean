import A211384Track22FiniteGreedyOriginVoucher

/-!
# Divisibility by an earlier loss and a private lower-to-upper collision
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_voucher_gap {A B C X Y Z : Nat} (hx : X≤Y) :
    ((B-Y)+(B-Y))-((C-Z)+(A-X)) ≤ (B+B-(C+A)) + (min (B-Y) (Z-Y)+min (B-Y) (Z-Y)) := by
  omega

theorem origin_voucher_route (hp : 0<p) (hv : ∀ j∈l,0<j) (hi : i∈l) :
    originVoucher p l i∣lossDiv p p i*originIntersection p l i^2 := by
  have hi' := hv i hi
  have hd : originBack 1 l i∣originBack p l i := by
    apply Finset.lcm_mono_fun
    intro j _
    rw [originLeaf,Nat.one_mul]
    exact divides (Nat.dvd_mul_left ..)
  have h₀ : 0<1 := by decide
  have h₁ := origin_increment_pos hp hi' l
  have h₂ := origin_increment_pos (Nat.mul_pos hp hp) hi' l
  have h₃ := origin_increment_pos h₀ hi' l
  have h₄ : 0<lossDiv p p i := loss_pos hp hi'
  have h₅ := origin_intersection_pos hp hi' l
  apply (Nat.factorization_prime_le_iff_dvd (origin_voucher_pos hp hi' l).ne'
    (Nat.mul_pos h₄ (Nat.pow_pos h₅)).ne').mp
  intro t _
  have hx := joint_value_dvd (origin_back_pos h₀ hv i) (origin_back_pos hp hv i) hd t
  rw [origin_value_mul h₄ (Nat.pow_pos h₅),origin_loss_value hp hi',
    originVoucher,joint_value_residual (Nat.pow_pos h₁) (Nat.mul_pos h₂ h₃),
    pow_two,pow_two,origin_value_mul h₁ h₁,origin_value_mul h₂ h₃,origin_value_mul h₅ h₅,
    originIntersection,Nat.factorization_gcd h₁.ne' (origin_offset_pos hp hv i).ne',
    Finsupp.inf_apply,originOffset,joint_value_residual (origin_back_pos (Nat.mul_pos hp hp) hv i)
      (origin_back_pos hp hv i),origin_increment_value hp hv hi,
    origin_increment_value (Nat.mul_pos hp hp) hv hi,origin_increment_value h₀ hv hi,Nat.one_mul]
  exact origin_voucher_gap hx

end A211384Rounding
#print axioms A211384Rounding.origin_voucher_route
