import A211384Track22OriginCornerRise

/-!
# The part of each earlier numerator absorbed by the side terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def riseSideCost (p q z i : Nat) :=
  Nat.gcd (riseNum p q i) (residual (Q (z/i) (p*i)*Q (z/i) (q*i)) (Q (z/i) i))

theorem rise_cost_dvd (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : 0< i ∧ i<z ∧ i∣z) :
    residual (riseNum p q i) (riseSideCost p q z i) ∣ cornerNum p q z := by
  have hr : 0<z/i := Nat.pos_of_mul_pos_right (show 0<z/i*i by rwa [Nat.div_mul_cancel hi.2.2])
  have hv := rise_num_cut hp hq hr hi.1
  rw [Nat.div_mul_cancel hi.2.2] at hv
  apply Nat.dvd_trans _ (cut_num_dvd hp hq hz hi)
  rw [riseSideCost,residual,←Nat.gcd_assoc,Nat.gcd_self]
  exact (residual_spec (rise_num_pos hp hq hi.1)).mpr hv

theorem rise_cost_positive (hp : 0<p) (hq : 0<q) (hi : 0< i) :
    0<riseSideCost p q z i := Nat.gcd_pos_of_pos_left _ (rise_num_pos hp hq hi)

theorem rise_cost_lower (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : 0< i ∧ i<z ∧ i∣z) :
    riseNum p q i∣cornerNum p q z*riseSideCost p q z i :=
  (residual_spec (rise_num_pos hp hq hi.1)).mp (rise_cost_dvd hp hq hz hi)

end A211384Rounding
#print axioms A211384Rounding.rise_cost_dvd
#print axioms A211384Rounding.rise_cost_lower
