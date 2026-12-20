import A211384Track22OriginCornerExchange

/-!
# Direct exchange at two complementary factors without excluding any common primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_loss_pair (hp : 0<p) (hq : 0<q) (hi : 0< i) :
    a (p*i)*a (q*i)∣lossDiv p q i*(a i*a (p*q*i)) :=
  (residual_spec (Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hi)))).mp
    (by rw [←loss_terms hp hq hi];exact Nat.dvd_refl _)

theorem corner_cross_pay
    {A B C D E F L M U V W Z : Nat}
    (hc : 0<C) (hd : 0<D) (he : 0<E)
    (h₁ : A*C∣U*(L*D)) (h₂ : B*E∣V*(F*Z))
    (h₃ : D*Z∣W*(E*M)) (hl : L∣x) (ht : F∣C) (hz : 0<Z) :
    A*B∣U*V*W*(x*M) := by
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hc (Nat.mul_pos he
    (Nat.mul_pos hd hz)))
  rw [show A*B*(C*(E*(D*Z)))=(A*C)*(B*E)*(D*Z) by ac_rfl]
  apply Nat.dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul h₁ h₂) h₃)
  exact Nat.dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right hl _))
    (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right ht _))) (Nat.dvd_refl _))
    ⟨1,by rw [Nat.mul_one];ac_rfl⟩

theorem corner_cross (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (hw : 0<w) :
    cornerRaw p q (r*(s*w)) (s*w) (r*w) ∣
      lossDiv p q (s*w)*lossDiv r p (q*w)*requirement r s (p*(q*w)) := by
  have h₁ := corner_loss_pair hp hq (Nat.mul_pos hs hw)
  have h₂ := corner_loss_pair hr hp (Nat.mul_pos hq hw)
  have h₃ := (need_spec hr hs (Nat.mul_pos hp (Nat.mul_pos hq hw))).mp
    (Nat.dvd_refl (requirement r s (p*(q*w))))
  rw [Nat.mul_left_comm r q, Nat.mul_assoc r p, Nat.mul_left_comm r p, Nat.mul_left_comm r q,
    ←Nat.mul_assoc p q (r*w)] at h₂
  rw [show r*(p*(q*w))=p*q*(r*w) by ac_rfl,show s*(p*(q*w))=p*q*(s*w) by ac_rfl,
    show r*s*(p*(q*w))=p*q*(r*(s*w)) by ac_rfl, Nat.mul_comm (a (p*q*(r*w)))] at h₃
  apply (residual_spec (Nat.mul_pos (positive (Nat.mul_pos hp (Nat.mul_pos hs hw)))
    (positive (Nat.mul_pos hq (Nat.mul_pos hr hw))))).mpr
  exact corner_cross_pay (positive (Nat.mul_pos hq (Nat.mul_pos hs hw)))
    (positive (Nat.mul_pos (Nat.mul_pos hp hq) (Nat.mul_pos hs hw)))
    (positive (Nat.mul_pos hp (Nat.mul_pos hq hw))) h₁ h₂ h₃ (divides (Nat.dvd_mul_left ..))
    (divides (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)))
    (positive (Nat.mul_pos (Nat.mul_pos hp hq) (Nat.mul_pos hr hw)))

end A211384Rounding
#print axioms A211384Rounding.corner_loss_pair
#print axioms A211384Rounding.corner_cross_pay
#print axioms A211384Rounding.corner_cross
