import A211384Track22OffsetLTogether

/-!
# Combining exact tripling laws over a polynomial range
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def OffsetFlat (z w : Nat) : Prop :=
  ∀ u, 0<u → ¬2∣u → u≤w → Q 2 (u*z)=Q 2 z ∧ Q 3 (u*z)=Q 3 z

theorem offset_power_odd (j : Nat) : ¬2∣3^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    exact offset_not_even ih (by decide)

theorem OffsetFlat.power (h : OffsetFlat z w) (hu : 0<u) (ho : ¬2∣u) (hb : 3^j*u≤w) :
    a (3^j*(u*z)) = Q 3 z^j * a (u*z) := by
  induction j with
  | zero => rw [Nat.pow_zero,Nat.one_mul,Nat.pow_zero,Nat.one_mul]
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hb
    have hh := Nat.le_mul_of_pos_left (3^j*u) (by decide : 0<3)
    have hx := h (3^j*u) (Nat.mul_pos (Nat.pow_pos (by decide)) hu)
      (offset_not_even (offset_power_odd j) ho) (by omega)
    rw [Nat.mul_assoc] at hx
    rw [Nat.pow_succ', Nat.mul_assoc,←quot 3, hx.2,ih (by omega),
      Nat.pow_succ',Nat.mul_assoc]

theorem OffsetFlat.double_power (h : OffsetFlat z w) (hu : 0<u) (ho : ¬2∣u)
    (hb : 3^j*u≤w) : a (3^j*(2*(u*z))) = Q 3 z^j * a (2*(u*z)) := by
  have hh := Nat.le_mul_of_pos_left u (Nat.pow_pos (by decide : 0<3) (n:=j))
  have hx := h (3^j*u) (Nat.mul_pos (Nat.pow_pos (by decide)) hu)
    (offset_not_even (offset_power_odd j) ho) hb
  rw [Nat.mul_assoc] at hx
  rw [Nat.mul_left_comm (3^j) 2,←quot 2,←quot 2,hx.1,
    (h u hu ho (by omega)).1,h.power hu ho hb,Nat.mul_left_comm]

theorem OffsetFlat.upper (h : OffsetFlat z w) (hn : Prior n) (hz : 0<z)
    (hd : 1<d) (ho : ¬2∣d) (hb : 3^j*d≤w) (hl : w*z<n) :
    a (3^j*d) ≤ Q 3 z^j * a d := by
  have hi := hn.row (Nat.pow_pos (by decide : 0<3) (n:=j)) hz hd
    (.inl (offset_power_odd j)) (by rw [Nat.mul_comm z d,←Nat.mul_assoc]
                                    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hb) hl)
  rw [Nat.mul_comm z d] at hi
  have hu := Nat.mul_le_mul_right (a (d*z)) hi
  rw [quot,h.power (by omega) ho hb] at hu
  have hx := Nat.le_of_mul_le_mul_right hu (positive (Nat.mul_pos (by omega : 0<d) hz))
  have hw := Nat.mul_le_mul_right (a d) hx
  rw [quot] at hw
  exact hw

end A211384Rounding
#print axioms A211384Rounding.offset_power_odd
#print axioms A211384Rounding.OffsetFlat.power
#print axioms A211384Rounding.OffsetFlat.double_power
#print axioms A211384Rounding.OffsetFlat.upper
