import A211384Track22FiniteTieFundCharge

/-!
# Subtracting the cost of the original deletion from the shared prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieNet (p q x d : Nat) :=
  residual (Nat.gcd (Q p d) (lossDiv p q d*tieShare p (x/d) (q*d))) (Q (x/d) d)

theorem tie_net_divides (hp : 1<p) (hq : 1<q) (hr : 1<r) (hd : 0<d) :
    tieShare p q (r*d) ∣ Q r (p*d)*tieNet p q (r*d) d := by
  have h₀ := Nat.mul_pos (by omega : 0<r) hd
  have h₁ := Nat.mul_pos (by omega : 0<q) hd
  have h₂ := Nat.mul_pos (by omega : 0<p) hd
  have h₃ := Nat.mul_pos (by omega : 0<p) h₁
  rw [tieNet,Nat.mul_div_cancel _ hd]
  have ha : residual (a (p*(r*d))*a (q*(r*d))) (modulus (p*q*(r*d))*a d) ∣
      Q r (p*d)*(lossDiv p q d*tieShare p r (q*d)) := by
    rw [tie_share_formula hp hr h₁,
      loss_terms (by omega) (by omega) hd,Nat.mul_left_comm r q,
      show p*r*(q*d)=p*q*(r*d) by ac_rfl]
    let m := modulus (p*q*(r*d))
    let b := residual (a (p*d)*a (q*d)) (a d*a (p*q*d))
    let c := residual (a (p*(q*d))*a (q*(r*d))) (m*a (q*d))
    have hb : a (p*d)*a (q*d)∣b*(a d*a (p*q*d)) :=
      (residual_spec (Nat.mul_pos (positive h₂) (positive h₁))).mp (Nat.dvd_refl _)
    have hc : a (p*(q*d))*a (q*(r*d))∣c*(m*a (q*d)) :=
      (residual_spec (Nat.mul_pos (positive h₃)
        (positive (Nat.mul_pos (by omega) h₀)))).mp (Nat.dvd_refl _)
    have hh : a (p*d)*a (q*(r*d))∣b*c*(m*a d) := by
      apply Nat.dvd_of_mul_dvd_mul_right (positive h₁)
      rw [Nat.mul_right_comm]
      apply Nat.dvd_trans (Nat.mul_dvd_mul_right hb _)
      rw [Nat.mul_assoc p q,show b*(a d*a (p*(q*d)))*a (q*(r*d))=
        b*a d*(a (p*(q*d))*a (q*(r*d))) by ac_rfl]
      convert Nat.mul_dvd_mul_left (b*a d) hc using 1
      ac_rfl
    apply (residual_spec (Nat.mul_pos (positive (Nat.mul_pos (by omega) h₀))
      (positive (Nat.mul_pos (by omega) h₀)))).mpr
    have hv := Nat.mul_dvd_mul_left (Q r (p*d)) hh
    rwa [←Nat.mul_assoc,quot,Nat.mul_left_comm r p,←Nat.mul_assoc (Q r (p*d))] at hv
  have hs := Nat.mul_pos (positive (Nat.mul_pos (by omega : 0<p) h₀))
    (positive (Nat.mul_pos (by omega : 0<q) h₀))
  have hb : residual (a (p*(r*d))*a (q*(r*d))) (modulus (p*q*(r*d))*a d) ∣
      Q r (p*d)*Q p d := by
    apply (residual_spec hs).mpr
    rw [Nat.mul_comm (modulus _), ←Nat.mul_assoc _ (a d), Nat.mul_assoc _ (Q p d),quot,quot,
      Nat.mul_left_comm r p,Nat.mul_assoc p q]
    exact Nat.mul_dvd_mul_left _ (in_modulus hp (Nat.mul_pos (by omega) h₀))
  have hv := Nat.dvd_gcd hb ha
  rw [Nat.gcd_mul_left] at hv
  have hv' := Nat.mul_dvd_mul_left (Q r (p*d)) ((residual_spec
    (Nat.gcd_pos_of_pos_left (lossDiv p q d*tieShare p r (q*d))
      (q_pos (by omega : 0<p) hd))).mp
      (Nat.dvd_refl (residual _ (Q r d))))
  rw [←Nat.mul_assoc] at hv'
  rw [tie_share_formula hp hq h₀,←quot r d,Nat.mul_comm (Q r d),←Nat.mul_assoc _ (a d),
    residual_cancel hs]
  apply (residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) hs)).mpr
  exact Nat.dvd_trans hv hv'

end A211384Rounding
#print axioms A211384Rounding.tie_net_divides
