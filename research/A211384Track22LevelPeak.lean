import A211384Track22LevelLoss

/-!
# A constant row at a peak forces a nontrivial opposite multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem loss_other (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    lossDiv p q z ∣ Q q z :=
  Nat.dvd_trans (loss_flip hp hq hz (Nat.dvd_refl _)) (residual_dvd ..)

theorem Peak.level_support (h : Peak p q z) (hz : ¬IsPrime z)
    (ho : p≠2 ∨ ¬2∣z) (he : Level p z) :
    lossDiv p q z ∣ multiplier (q*z) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hv := h.base
  apply (multiplier_deletions (Nat.lt_trans hv (lt_index hq (by omega)))).mpr
  intro r x hr hx
  by_cases hh : q=r
  · subst r
    rw [←Nat.mul_left_cancel (by omega : 0<q) hx]
    exact loss_other (by omega) (by omega) (by omega)
  have hr' := hr.large
  obtain ⟨y,hy⟩ := (hr.coprime_of_not_dvd (fun hd => hh
    ((h.pair.right.factors r hd).resolve_left (by omega)).symm)).dvd_of_dvd_mul_left
    (show r∣q*z from ⟨x,hx⟩)
  have hy' : 1<y := by
    by_cases hi : y=1
    · rw [hi,Nat.mul_one] at hy
      exact False.elim (hz (by rwa [hy]))
    have := Nat.pos_of_mul_pos_left (by omega : 0<r*y)
    omega
  rw [hy,Nat.mul_left_comm] at hx
  have hi := he r y hr hy
  subst z
  rw [←Nat.mul_left_cancel (by omega : 0<r) hx]
  exact h.support hr (ho.imp_right (fun hf hh=>hf (by subst r;exact Nat.dvd_mul_right ..))) hy' hi

theorem Peak.level_not_reset (h : Peak p q z) (hz : ¬IsPrime z)
    (ho : p≠2 ∨ ¬2∣z) (he : Level p z) :
    a (q*z) ≠ modulus (q*z) := by
  intro hh
  have hi := h.level_support hz ho he
  rw [multiplier,hh,Nat.div_self (modulus_pos _)] at hi
  have := Nat.eq_one_of_dvd_one hi
  have := h.big
  omega

end A211384Rounding
#print axioms A211384Rounding.loss_other
#print axioms A211384Rounding.Peak.level_support
#print axioms A211384Rounding.Peak.level_not_reset
