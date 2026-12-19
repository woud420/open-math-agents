import A211384Track22OffsetLCeilEscape

/-!
# Explicit bounds for the other prime when the first multiplier is at least three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.offset_double_record (h : Prior n) (hl : recordBox (r*r)<n) :
    ∃ d, 1<d ∧ d≤2*recordBox (r*r) ∧ r<Q 2 d := by
  obtain ⟨d,hd,hh,hr⟩ := h.offset_record hl
  by_cases he : r<Q 2 d
  · exact ⟨d,hd,by omega,he⟩
  refine ⟨2*d,by omega,by omega,?_⟩
  apply Nat.lt_of_not_ge
  intro hv
  have ha := Nat.mul_le_mul hv (Nat.le_of_not_lt he)
  rw [←q_mul (by decide : 0<2) (by omega : 0<d)] at ha
  have hu := Nat.mul_lt_mul_of_pos_right hr
    (positive (by omega : 0<d))
  have hx := Nat.mul_le_mul_right (a d) ha
  rw [quot] at hu hx
  exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt hx hu) (term_mono (by omega))

theorem Prior.offset_double_ridge (h : Prior n)
    (hp : 3≤p) (ht : 8*recordBox (r*r)≤x) (hl : p*x≤n) :
    r<Q p x := by
  have hn := Nat.mul_le_mul_right x hp
  have hv := recordBox_ge (r*r)
  obtain ⟨d,hd,hh,hr⟩ := h.offset_double_record (by omega : recordBox (r*r)<n)
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<x)
  have hu := h.row (by decide : 0<2) hi hd (.inr ho) (by omega)
  have ht' := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hr hu)
    (positive (by omega : 0< i*d))
  rw [quot] at ht'
  apply Nat.lt_of_mul_lt_mul_right (a:=a x)
  rw [quot]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono h₁))
    (Nat.lt_of_lt_of_le ht' (term_mono (by omega)))

theorem Prior.offset_odd_cap (h : Prior (p*q*z)) (hp : 3≤p)
    (hl : Q p (q*z)≤Q p z) : q*z<8*recordBox (Q p z*Q p z) := by
  apply Nat.lt_of_not_ge
  intro hx
  exact Nat.not_le_of_lt (h.offset_double_ridge hp hx (by rw [Nat.mul_assoc])) hl

theorem Peak.offset_odd_cap (h : Peak p q z) (hp : 3≤p) :
    q*z<8*recordBox (Q p z*Q p z) :=
  h.before.offset_odd_cap hp (Nat.le_of_lt h.loss)

end A211384Rounding
#print axioms A211384Rounding.Prior.offset_double_record
#print axioms A211384Rounding.Prior.offset_double_ridge
#print axioms A211384Rounding.Prior.offset_odd_cap
#print axioms A211384Rounding.Peak.offset_odd_cap
