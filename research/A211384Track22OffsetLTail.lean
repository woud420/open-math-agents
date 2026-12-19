import A211384Track22OffsetLTailGap

/-!
# Forcing equality of every doubling and tripling quotient throughout an interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_odd_floor (hz : 0<z) (ht : (2*t+1)*z≤x) :
    ∃ i, 2*t≤i ∧ ¬2∣i ∧ i*z≤x ∧ x≤(i+2)*z ∧ (i+2)*z≤x+2*z := by
  have hv := Nat.le_div_iff_mul_le hz |>.mpr ht
  have hh := Nat.div_mul_le_self x z
  have hu := Nat.lt_mul_div_succ x hz
  rw [Nat.mul_comm z,Nat.add_mul,Nat.one_mul] at hu
  by_cases he : 2∣x/z
  · let i := x/z-1
    have hx : i+1=x/z := by unfold i;omega
    have ha : i*z+z=x/z*z := by rw [←hx,Nat.add_mul,Nat.one_mul]
    exact ⟨i,by omega,by omega,by omega,by rw [Nat.add_mul];omega,
      by rw [Nat.add_mul];omega⟩
  exact ⟨x/z,by omega,he,hh,by rw [Nat.add_mul];omega,by rw [Nat.add_mul];omega⟩

theorem OffsetFlat.tail (h : OffsetFlat z w) (hn : Prior n)
    (hz : 3≤z) (ht : 1<t) (ho : ¬2∣t) (hk : t=k*z+1)
    (hx : (2*t+1)*z≤x) (hb : x+2*z≤b) (hw : 576*b^5≤w) (hl : w*z<n)
    (hs : Q 3 z * (a t-a (t-1)) ≤ a (t-1)) :
    Q 2 x=Q 2 z ∧ Q 3 x=Q 3 z := by
  obtain ⟨i,hi,ho',h₁,h₂,h₃⟩ := offset_odd_floor (by omega) hx
  have hp := h.price_two hn hz ht ho hk hi (Nat.le_trans h₃ hb) hw hl hs
  have hu := Nat.le_mul_of_pos_right (i+2) (by omega : 0<z)
  have hh := Nat.pow_le_pow_right (by omega : 0<b) (by decide : 1≤5)
  rw [Nat.pow_one] at hh
  have ha := h i (by omega) ho' (by omega)
  have hc := h (i+2) (by omega) (by omega) (by omega)
  have hd : Q 2 z≤Q 3 z := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
    rw [quot,quot]
    exact term_mono (by omega)
  exact ⟨offset_squeeze h₁ h₂ ha.1 hc.1 (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ hd) hp),offset_squeeze h₁ h₂ ha.2 hc.2 hp⟩

end A211384Rounding
#print axioms A211384Rounding.offset_odd_floor
#print axioms A211384Rounding.OffsetFlat.tail
