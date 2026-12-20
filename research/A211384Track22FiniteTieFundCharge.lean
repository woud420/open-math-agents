import A211384Track22FiniteTieFundRoute

/-!
# A single deletion charge using earlier and present orientations
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieCharge (p q x d : Nat) :=
  Nat.gcd (deleted p (x/d) d)
    (lossDiv p q d*Nat.gcd (Q (x/d) (q*d)) (tieShare p (x/d) (q*d)))

theorem tie_share_down (hp : 1<p) (hq : 1<q) (hr : 1<r) (hd : 0<d) :
    tieShare p q (r*d) ∣ Q r (p*d)*(Q r (q*d)*lossDiv p q d) := by
  have h₁ := Nat.mul_pos (by omega : 0<p) hd
  have h₂ := Nat.mul_pos (by omega : 0<q) hd
  have h₃ := Nat.mul_pos (by omega : 0<r) hd
  rw [tie_share_formula hp hq h₃,loss_terms (by omega) (by omega) hd]
  have ht := (residual_spec (Nat.mul_pos (positive h₁) (positive h₂))).mp
    (Nat.dvd_refl (residual (a (p*d)*a (q*d)) (a d*a (p*q*d))))
  apply (residual_spec (Nat.mul_pos (positive (Nat.mul_pos (by omega) h₃))
    (positive (Nat.mul_pos (by omega) h₃)))).mpr
  have hv := Nat.mul_dvd_mul_left (Q r (q*d)) ht
  rw [Nat.mul_left_comm _ (a (p*d)),quot,Nat.mul_left_comm r q] at hv
  have hh := Nat.mul_dvd_mul_left (Q r (p*d)) hv
  rw [←Nat.mul_assoc,quot,Nat.mul_left_comm r p,
    ←Nat.mul_assoc (Q r (q*d)),←Nat.mul_assoc (Q r (p*d))] at hh
  apply Nat.dvd_trans hh
  apply Nat.mul_dvd_mul_left
  rw [Nat.mul_comm (a d),show p*q*(r*d)=r*(p*q*d) by ac_rfl]
  exact Nat.mul_dvd_mul (in_modulus hr (Nat.mul_pos (Nat.mul_pos (by omega)
    (by omega)) hd)) (divides (Nat.dvd_mul_left ..))

theorem tie_share_cross (hp : 1<p) (hq : 1<q) (hr : 1<r) (hd : 0<d) :
    tieShare p q (r*d) ∣ Q r (p*d)*tieCharge p q (r*d) d := by
  rw [tieCharge,Nat.mul_div_cancel _ hd]
  have hu := tie_share_down hp hq hr hd
  rw [Nat.mul_comm (Q r (q*d))] at hu
  have hv := Nat.dvd_gcd hu (tie_share_route hp hq hr hd)
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left] at hv
  rw [←Nat.gcd_mul_left]
  apply Nat.dvd_gcd _ hv
  have hh := (tie_share_dvd p q (r*d)).1
  apply Nat.dvd_trans hh
  unfold deleted
  apply Nat.dvd_of_mul_dvd_mul_right (q_pos (by omega : 0<r) hd)
  rw [ratio_swap hd,Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left _ ((residual_spec (q_pos (by omega : 0<p) hd)).mp
    (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.tie_share_down
#print axioms A211384Rounding.tie_share_cross
