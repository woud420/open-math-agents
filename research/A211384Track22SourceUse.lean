import A211384Track22SourceSquare

/-!
# Using the inherited denominator without a simultaneous reset assumption
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem need_dvd_mul (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    requirement p q z∣multiplier (p*z)*multiplier (q*z)*inherited p q z := by
  apply (need_spec hp hq hz).mpr
  rw [←multiplier_eq (Nat.mul_pos hp hz),←multiplier_eq (Nat.mul_pos hq hz),
    Nat.mul_mul_mul_comm (multiplier (p*z)),Nat.mul_assoc _ (inherited ..)]
  exact Nat.mul_dvd_mul_left _ ((inherited_spec ..).mp (Nat.dvd_refl _))

theorem inherited_le (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hd : Q p (q*z)<Q p z) :
    multiplier (p*q*z)<multiplier (p*z)*multiplier (q*z)*inherited p q z :=
  Nat.lt_of_lt_of_le (need_bigger hp hq hz hd) (Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (mul_pos_of_step (Nat.mul_pos hp hz))
      (mul_pos_of_step (Nat.mul_pos hq hz))) (inherited_pos ..))
    (need_dvd_mul hp hq hz))

theorem Crossing.no_both (h : Crossing p q z)
    (hl : inherited p q z ≤ multiplier (p*q*z)) :
    ¬(a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z)) := by
  rintro ⟨he,hf⟩
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hh := need_bigger (by omega) (by omega) (by omega) h.drop
  rw [requirement,he,hf] at hh
  exact Nat.not_le_of_lt hh hl

theorem Peak.pair_failure (h : Peak p q z) (hz : 3≤z)
    (hs : share p q z (a (z-1)+2)) (hb : CoversPairs p q z b) (hi : 0<b)
    (hl : (b-1)*modulus (p*q*z)≤a (p*q*z-1)) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  have hv := h.pair.left.large
  have hw := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  exact (h.crossing hz).one_side hs ((h.crossing hz).no_both (Nat.le_trans
    (Nat.le_of_dvd hi ((inherited_iff h.pair.left h.pair.right (by omega : 0<z)).mpr hb))
    (greedy_floor (by omega) hi hl)))

theorem Peak.diag_failure (h : Peak p p z) (hz : 3≤z)
    (hs : share p p z (a (z-1)+2)) (hb : DiagCap p z b) (hi : 0<b)
    (hl : (b-1)*modulus (p*p*z)≤a (p*p*z-1)) :
    (∀ d, 0<d → ¬(test p p z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 :=
  h.pair_failure hz hs ((inherited_iff h.pair.left h.pair.right (by omega : 0<z)).mp
    ((inherited_square h.pair.left (by omega : 0<z)).mpr hb)) hi hl

end A211384Rounding
#print axioms A211384Rounding.need_dvd_mul
#print axioms A211384Rounding.inherited_le
#print axioms A211384Rounding.Crossing.no_both
#print axioms A211384Rounding.Peak.pair_failure
#print axioms A211384Rounding.Peak.diag_failure
