import A211384Track22OriginRungCancel

/-!
# Four powers when the first selected prime is strictly smaller
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_split_strict (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2)) (hf : (test p q (r*x)).fits (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (hr : 1<r) (hp : 3≤p) (hq : 3≤q) (hl : p<r) :
    a (r*x-1)^4*a (p*q*x)<9*multiplier (p*q*(r*x))^3*modulus (p*q*(r*x)) := by
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have ht := Nat.lt_of_lt_of_le (h.rung_grow hz hs hf hh)
    (Nat.mul_le_mul_left _ (Nat.le_trans (h.interp_half (by omega) hp)
      (Nat.mul_le_mul_left _ (term_mono (show (r*x+1)/2≤r*x-1 by omega)))))
  rw [Nat.pow_succ _ 2,←Nat.mul_assoc _ (Q ..)] at ht
  have hu := Nat.lt_of_mul_lt_mul_right ht
  have ha := h.symm.joint_project hr (.inl (by omega)) hx
  have hd := Nat.mul_lt_mul_of_pos_right hl hx
  have hv := Nat.mul_le_mul ha (term_mono (by omega : p*x≤r*x-1))
  rw [quot,←Nat.mul_assoc q p,Nat.mul_comm q p] at hv
  have hz' := h.rung_grow hz hs hf hh
  have hi := Nat.mul_lt_mul_of_lt_of_lt hu hz'
  have ht' := Nat.mul_lt_mul_of_pos_right hi
    (positive (Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)) hx))
  apply Nat.lt_of_mul_lt_mul_right (a:=a (r*x-1))
  rw [Nat.mul_right_comm (_^4),←Nat.pow_succ,show Nat.succ 4=2+3 by decide,Nat.pow_add]
  apply Nat.lt_of_lt_of_le ht'
  apply Nat.le_trans (Nat.mul_le_mul_left _ hv)
  have he : Q p (q*(r*x))*(Q q (r*x)*a (r*x))=
      multiplier (p*q*(r*x))*modulus (p*q*(r*x)) := by
    rw [quot,quot,←Nat.mul_assoc p q,multiplier_eq
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))]
  rw [Nat.pow_succ (multiplier ..) 2,Nat.mul_assoc 9,
    Nat.mul_assoc (_^2),←he,show 9=3*3 by decide,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_split_strict
