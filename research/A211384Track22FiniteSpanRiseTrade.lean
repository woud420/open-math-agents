import A211384Track22FiniteSpanRiseFrontCost

/-!
# The trade between width below a prime power and density above it
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem span_rise_capacity (hk : 0<k) (hz : 196≤z) :
    14*12^k≤a (Nat.sqrt z)^(2*k) := by
  have hs := Nat.le_sqrt.mpr (by omega : 14*14≤z)
  have hx := Nat.le_trans hs (above (by omega)).le
  have h₁ : 14≤a (Nat.sqrt z)^k := Nat.le_trans hx (Nat.le_self_pow (by omega) _)
  have h₂ : 12^k≤a (Nat.sqrt z)^k := Nat.pow_le_pow_left (by omega) _
  rw [Nat.two_mul,Nat.pow_add]
  exact Nat.mul_le_mul h₁ h₂

theorem span_rise_trade (hk : 0<k) (hz : 196≤z) (hu : 0<u)
    (hv : v+w=2*k) (hp : 1<q)
    (hl : ∀ r∈rungFront q z u,q<r) (hw : ScaleWidth q (rungFront q z u) (v+1)) :
    (14*12^k*rungPaid q z u)^u*a (z-1)^((w+1)*u) ≤
      a (z-1)^(2*(k+1)*u)*a (Nat.sqrt z)^((w+1)*u-1) := by
  have ha := Nat.pow_le_pow_left (span_rise_front_cost hp (by omega) hl hw) u
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at ha
  have hb := Nat.pow_le_pow_left (span_rise_capacity hk hz) u
  rw [←Nat.pow_mul,←hv,Nat.add_mul,Nat.pow_add] at hb
  have hc : w*u≤(w+1)*u-1 := by rw [Nat.succ_mul];omega
  have hd := Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (positive (Nat.sqrt_pos.mpr (by omega))) hc))
  rw [Nat.mul_pow (14*12^k)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd))
  rw [show 2*(k+1)=v+1+(w+1) by omega,Nat.add_mul (v+1),Nat.pow_add _ ((v+1)*u)]
  exact Nat.le_trans (Nat.le_of_eq (by ring))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha))

end A211384Rounding
#print axioms A211384Rounding.span_rise_capacity
#print axioms A211384Rounding.span_rise_trade
