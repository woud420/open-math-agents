import A211384Track22LevelStrict
import A211384Track22MixedFloor

/-!
# A strictly lower doubling quotient before the peak at an odd base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.level_below (h : Peak 2 q z) (hc : ¬IsPrime z) (ho : ¬2∣z)
    (hm : multiplier (q*z)≤multiplier (2*q*z)) :
    ∃ r x, IsPrime r ∧ r≠q ∧ z=r*x ∧ 1<x ∧ q<q*x ∧ q*x<q*z ∧
      Q 2 x≤Q 2 (q*x) ∧ Q 2 (q*x)<Q 2 z := by
  have hq := h.pair.right.large
  obtain ⟨r,x,hr,hh,he,hx,hu,hv,_⟩ := h.level_strict hc (.inr ho)
    (by decide : 0<1) (by rwa [Nat.one_mul])
  refine ⟨r,x,hr,hh,he,hx,?_,?_,hu,hv⟩
  · rw [Nat.mul_comm q x];exact lt_index hx (by omega)
  rw [he]
  exact Nat.mul_lt_mul_of_pos_left (lt_index hr.large (by omega)) (by omega)

theorem Peak.level_witness (h : Peak 2 q z) (hc : ¬IsPrime z) (ho : ¬2∣z)
    (he : a (q*z)=modulus (q*z)) :
    ∃ r x, IsPrime r ∧ r≠q ∧ z=r*x ∧ 1<x ∧ q<q*x ∧ q*x<q*z ∧
      Q 2 x≤Q 2 (q*x) ∧ Q 2 (q*x)<Q 2 z := by
  have hz := h.base
  have hq := h.pair.right.large
  have hh : multiplier (q*z)=1 := by rw [multiplier,he,Nat.div_self (modulus_pos _)]
  apply h.level_below hc ho
  rw [hh]
  exact mul_pos_of_step (Nat.mul_pos (by omega) (by omega))

theorem Peak.level_floor (h : Peak 2 q z) (hc : ¬IsPrime z) (ho : ¬2∣z)
    (hf : Lower (2*q*z) 2 u (Q 2 z)) (hu : u≤2*q) :
    multiplier (2*q*z)<multiplier (q*z) := by
  apply Nat.lt_of_not_ge
  intro hm
  obtain ⟨r,x,_,_,_,hx,_,he,_,hh⟩ := h.level_below hc ho hm
  have hl := Nat.mul_le_mul_right q (by omega : 2≤x)
  rw [Nat.mul_comm x q] at hl
  exact Nat.not_le_of_lt hh (hf (q*x) (by omega) (by rw [Nat.mul_assoc];omega))

theorem OddFloor.level_on (h : OddFloor n b t u c y)
    (hl : u≤p) : LevelOn 2 p y := by
  intro i hi hd
  have hy := h.large
  rw [h.low]
  exact h.same hd (Nat.le_trans hl (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd
    (by omega : 0<y)) hi))

end A211384Rounding
#print axioms A211384Rounding.Peak.level_below
#print axioms A211384Rounding.Peak.level_witness
#print axioms A211384Rounding.Peak.level_floor
#print axioms A211384Rounding.OddFloor.level_on
