import A211384Track22OffsetLEnvelope

/-!
# A large relative jump at z transfers to every short interval between multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_spread_step (hz : 3≤z) (hi : i+3≤z) :
    ∃ d, ¬2∣d ∧ 1<d ∧ d≤(i+1)*z ∧ z*(i*z)<(z-1)*d := by
  have hs : z*(i*z)<(z-1)*((i+1)*z-1) := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one,Nat.add_mul,
      Nat.one_mul,Nat.mul_add]
    have hh := Nat.mul_le_mul_right z hi
    rw [Nat.add_mul] at hh
    omega
  have hm : z≤(i+1)*z := Nat.le_mul_of_pos_left _ (by omega)
  by_cases he : 2∣(i+1)*z
  · exact ⟨(i+1)*z-1,by omega,by omega,by omega,hs⟩
  exact ⟨(i+1)*z,he,by omega,Nat.le_refl _,Nat.lt_of_lt_of_le hs
    (Nat.mul_le_mul_left _ (Nat.sub_le ..))⟩

theorem OffsetFlat.spread (h : OffsetFlat z w) (hn : Prior n) (hz : 3≤z)
    (hi : 0<i) (hs : i+3≤z) (hw : 576*(z*z)^5≤w) (hl : w*z<n) :
    a z*a (i*z) < a (z-1)*a ((i+1)*z) := by
  obtain ⟨d,ho,hd,hu,hc⟩ := offset_spread_step hz hs
  have hi' := Nat.mul_le_mul_right z (by omega : i+1≤z)
  have hv := Nat.mul_le_mul_right z (by omega : i≤z)
  have hx := Nat.le_mul_of_pos_left z (by omega : 0<z)
  have hp := h.compare hn (by omega) (by decide : 0<1) hi (by omega : 1<z-1) hd
    (by omega : 1*z≤z*z) hv (by omega) (by omega) (by rw [Nat.one_mul];exact hc)
    hw hl (.inl ho)
  rw [Nat.one_mul] at hp
  exact Nat.lt_of_lt_of_le hp (Nat.mul_le_mul_left _ (term_mono hu))

theorem OffsetFlat.spread_many (h : OffsetFlat z w) (hn : Prior n) (hz : 3≤z)
    (hi : 0<i) (hs : i+j+2≤z) (hw : 576*(z*z)^5≤w) (hl : w*z<n) :
    a z^j * a (i*z) ≤ a (z-1)^j * a ((i+j)*z) := by
  induction j with
  | zero => rw [Nat.pow_zero,Nat.pow_zero];exact Nat.le_refl _
  | succ j ih =>
    have hh := h.spread hn hz (by omega : 0<i+j) (by omega) hw hl
    have hu := Nat.mul_le_mul_left (a z) (ih (by omega))
    have hv := Nat.mul_le_mul_left (a (z-1)^j) (Nat.le_of_lt hh)
    rw [Nat.pow_succ',Nat.mul_assoc, Nat.pow_succ,Nat.mul_assoc]
    rw [Nat.mul_left_comm (a z) (a (z-1)^j)] at hu
    exact Nat.le_trans hu hv

end A211384Rounding
#print axioms A211384Rounding.offset_spread_step
#print axioms A211384Rounding.OffsetFlat.spread
#print axioms A211384Rounding.OffsetFlat.spread_many
