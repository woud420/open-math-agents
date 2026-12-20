import A211384Track22OriginCornerRiseCost

/-!
# Separate losses inherited at one deletion from differences between two deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def riseGap (p q i j : Nat) :=
  Nat.gcd (residual (Q p i) (Q p j)) (residual (Q p (q*i)) (Q p (q*j)))

def riseCross (p q i j : Nat) := Nat.gcd (riseGap p q i j) (riseGap q p j i)

theorem rise_gap_div (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j)
    (h₁ : i∣z) (h₂ : j∣z) (hl : j<z) (hu : lossDiv p q i∣u) (hv : lossDiv p q j∣u) :
    residual (cornerRaw p q z i j) u ∣ riseGap p q i j := by
  have he := corner_raw_direct hp hq hi hj h₁ h₂ hl
  have hd := Nat.pos_of_dvd_of_pos
    (residual_dvd (a (p*i)*a (q*j)) (a z*modulus (p*q*z)))
    (Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj)))
  apply Nat.dvd_gcd
  · apply (residual_spec hd).mpr
    exact Nat.dvd_trans he (Nat.dvd_trans (residual_route (q_pos hp hi) (q_pos hp hj))
      (Nat.mul_dvd_mul_left _ hv))
  apply (residual_spec hd).mpr
  rw [Nat.mul_comm _ u]
  exact Nat.dvd_trans he (Nat.dvd_trans (residual_route (q_pos hp hi) (q_pos hp (Nat.mul_pos hq hi)))
    (Nat.mul_dvd_mul_right hu _))

theorem rise_symmetric (hp : 0<p) (hq : 0<q) (hx : 0<x) :
    lossDiv p q x=lossDiv q p x := by
  rw [loss_terms hp hq hx,loss_terms hq hp hx,Nat.mul_comm p q,Nat.mul_comm (a (p*x))]

theorem rise_cross_div (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j)
    (h₁ : i∣z) (h₂ : j∣z) (hl : j<z) (hr : i<z)
    (hu : lossDiv p q i∣u) (hv : lossDiv p q j∣u) :
    cornerRaw p q z i j∣riseCross p q i j*u := by
  have hd := Nat.pos_of_dvd_of_pos
    (residual_dvd (a (p*i)*a (q*j)) (a z*modulus (p*q*z)))
    (Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj)))
  apply (residual_spec hd).mp
  apply Nat.dvd_gcd (rise_gap_div hp hq hi hj h₁ h₂ hl hu hv)
  rw [corner_link_swap]
  exact rise_gap_div hq hp hj hi h₂ h₁ hr (by rwa [rise_symmetric hq hp hj])
    (by rwa [rise_symmetric hq hp hi])

end A211384Rounding
#print axioms A211384Rounding.rise_gap_div
#print axioms A211384Rounding.rise_symmetric
#print axioms A211384Rounding.rise_cross_div
