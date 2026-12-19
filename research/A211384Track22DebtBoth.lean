import A211384Track22DebtRatio

/-!
# Accounting for smaller denominators when exchanging both sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem denominator_cross {s : Nat} (hp : 0<p) (hq : 0<q)
    (hr : 0<r) (hs : 0<s) (hw : 0<w) :
    lossDiv p q (r*(s*w)) ∣
      Q r (p*(s*w))*Q s (q*(r*w))*
        (lossDiv p q (s*w)*lossDiv r p (q*w)*lossDiv r s (p*(q*w))) := by
  have h₁ := denominator_split hp hq hr (Nat.mul_pos hs hw)
  have h₂ := denominator_split hr hp hs (Nat.mul_pos hq hw)
  rw [Nat.mul_left_comm s q w,Nat.mul_left_comm r q w] at h₂
  have h₃ := loss_flip hr hp (Nat.mul_pos hq (Nat.mul_pos hs hw))
    (Nat.dvd_refl (lossDiv r p (q*(s*w))))
  have h₄ := loss_flip hp hr (Nat.mul_pos hq (Nat.mul_pos hs hw))
    (Nat.dvd_refl (lossDiv p r (q*(s*w))))
  rw [Nat.dvd_antisymm h₄ h₃] at h₁
  exact Nat.dvd_trans (Nat.dvd_trans h₁ (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ h₂)))
    (by exact ⟨1,by rw [Nat.mul_one];ac_rfl⟩)

theorem denominator_rule {s : Nat} (hp : 0<p) (hq : 0<q)
    (hr : 0<r) (hs : 0<s) (hw : 0<w)
    (hb : lossDiv p q (s*w)*lossDiv r p (q*w)*lossDiv r s (p*(q*w))∣b)
    (hh : ∀ c, Nat.Coprime t c → ¬lossDiv p q (r*(s*w))∣c*b)
    (hu : Nat.Coprime t (Q r (p*(s*w)))) (hv : Nat.Coprime t (Q s (q*(r*w)))) :
    False :=
  hh _ (hu.mul_right hv) (Nat.dvd_trans (denominator_cross hp hq hr hs hw)
    (Nat.mul_dvd_mul_left _ hb))

end A211384Rounding
#print axioms A211384Rounding.denominator_cross
#print axioms A211384Rounding.denominator_rule
