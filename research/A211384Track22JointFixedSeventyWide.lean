import A211384Track22JointFixedSeventyPack

/-!
# Eight thirds across each wide gap at 71
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_seventy_wide (h : Prior n) (hz : 10000≤z)
    (ht : 2*(71*z)+100≤t) (hn : 2*(71*t)<n)
    (hg : Q 2 z≤b) (hi : Q 2 (71*z)≤b) (hj : Q 2 t≤b) (hk : Q 2 (71*t)≤b) :
    Q 71 z^8≤b^45*Q 71 t^3 := by
  have ha := h.fixed_seventy_last (by decide : 53≤71) (by decide) hz ht (by omega) hg hi hj
  have hb := h.fixed_seventy_pack (by omega : 10000≤t) (by omega) hj
  have hc := Nat.mul_le_mul_right (a (71*t)) hk
  rw [quot] at hc
  have hd := Nat.le_trans hb (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_trans (term_mono (by omega)) hc) 3))
  have hf := Nat.pow_le_pow_left ha 8
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hf
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (positive (by omega : 0<t)) (n:=3))
  rw [Nat.mul_assoc (b^45),←Nat.mul_pow,quot]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hf)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hd)
  rw [Nat.mul_pow,←Nat.mul_assoc,←Nat.pow_add,←Nat.mul_assoc,←Nat.pow_add]

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_seventy_wide
