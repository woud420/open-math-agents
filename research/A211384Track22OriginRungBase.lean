import A211384Track22OriginRungWide

/-!
# Charging many copies of the jump to the available intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rung_base_charge {Y C X A R T : Nat}
    (he : Y^(d+1)<C*X) (hh : X≤T*A) (ha : A≤Y) (hk : 0<k)
    (hr : C^k≤R^m) (ht : T^k*R^m≤Y^(d*k)) : False := by
  have hu := Nat.lt_of_lt_of_le he (Nat.mul_le_mul_left _ (Nat.le_trans hh
    (Nat.mul_le_mul_left _ ha)))
  rw [Nat.pow_succ,←Nat.mul_assoc] at hu
  have hl := Nat.pow_lt_pow_left (Nat.lt_of_mul_lt_mul_right hu) (by omega : k≠0)
  rw [←Nat.pow_mul,Nat.mul_comm C,Nat.mul_pow] at hl
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ hr) ht) hl

theorem rung_base_charge_paid {Y C X A R T : Nat}
    (he : Y^(d+1)<C*X) (hh : X≤b*T*A) (ha : A≤Y) (hk : 0<k)
    (hr : (C*b)^k≤R^m) (ht : T^k*R^m≤Y^(d*k)) : False := by
  have hv := Nat.lt_of_lt_of_le he (Nat.mul_le_mul_left _ hh)
  rw [Nat.mul_assoc b,←Nat.mul_assoc C] at hv
  exact rung_base_charge hv (Nat.le_refl _) ha hk hr ht

end A211384Rounding
#print axioms A211384Rounding.rung_base_charge
#print axioms A211384Rounding.rung_base_charge_paid
