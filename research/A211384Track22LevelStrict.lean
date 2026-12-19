import A211384Track22LevelBefore

/-!
# Forcing a strict earlier increase when the opposite multiplier is small
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.level_strict (h : Peak p q z) (hc : ¬IsPrime z) (ho : p≠2 ∨ ¬2∣z)
    (hb : 0<b) (hm : b*multiplier (q*z)≤multiplier (p*q*z)) :
    ∃ r x, IsPrime r ∧ r≠q ∧ z=r*x ∧ 1<x ∧
      Q p x≤Q p (q*x) ∧ Q p (q*x)<Q p z ∧ ¬Q p z∣b*Q p (q*x) := by
  apply Classical.byContradiction
  intro hn
  apply Nat.not_le_of_lt (h.level_price hb ?_) hm
  intro r x hr hi he
  have hz := h.base
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hx' : 1<x := by
    by_cases hh : x=1
    · rw [hh,Nat.mul_one] at he
      exact False.elim (hc (he.symm ▸ hr))
    omega
  have ho' : p≠2 ∨ r≠2 := ho.imp_right (fun hf hh=>hf (by rw [he,hh];exact Nat.dvd_mul_right ..))
  subst z
  have hh := h.chain hr ho' hx'
  by_cases hu : Q p (q*x)=Q p (r*x)
  · rw [hu];exact Nat.dvd_mul_left ..
  exact Classical.byContradiction fun hh' => hn ⟨r,x,hr,hi,rfl,hx',hh.1,by omega,hh'⟩

theorem Peak.level_reset_strict (h : Peak p q z) (hc : ¬IsPrime z)
    (ho : p≠2 ∨ ¬2∣z) (he : a (q*z)=modulus (q*z)) :
    ∃ r x, IsPrime r ∧ r≠q ∧ z=r*x ∧ 1<x ∧
      Q p x≤Q p (q*x) ∧ Q p (q*x)<Q p z ∧ ¬Q p z∣multiplier (p*q*z)*Q p (q*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := h.base
  refine h.level_strict hc ho (mul_pos_of_step (Nat.mul_pos (Nat.mul_pos
    (by omega) (by omega)) (by omega))) ?_
  rw [show multiplier (q*z)=1 by rw [multiplier,he,Nat.div_self (modulus_pos _)],Nat.mul_one]
  exact Nat.le_refl _

end A211384Rounding
#print axioms A211384Rounding.Peak.level_strict
#print axioms A211384Rounding.Peak.level_reset_strict
