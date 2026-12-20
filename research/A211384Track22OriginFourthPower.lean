import A211384Track22OriginFourthLocate

/-!
# Turning the support bound into a fixed power at one prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem root_power_save {L H Z R G A : Nat} (ha : A=25344) (hh : 0<H)
    (hz : Z<2^L) (hl : L≤3*i) (hg : H*G≤12*i) (hr : 2^(i^2)≤R^(352*H)) :
    Z^(2*G)≤R^A := by
  apply Nat.le_of_not_lt
  intro he
  have hu := Nat.pow_lt_pow_left he (show 352*H≠0 by omega)
  rw [←Nat.pow_mul,Nat.mul_comm A,Nat.pow_mul] at hu
  have hb := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hr _) hu
  have ht := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Nat.le_of_lt hz) (2*G)) (352*H))
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at ht
  apply Nat.not_lt_of_ge _ ht
  apply Nat.pow_le_pow_right (by decide)
  rw [show L*(2*G*(352*H))=L*(H*G)*(2*352) by ac_rfl]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hg))
  rw [Nat.pow_two,ha,show 25344=3*12*(2*352) by decide]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.root_power_save
