import A211384Track22InterpPackCompare

/-!
# A quantitative bound on the decrease in the opposite quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.pack_charge (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    Q p z*interior q z < (Q p (z-1)-Q p z)*a (q*(z-1))+a (p*q) := by
  obtain ⟨u,he⟩ := show G p q z∣Q p z from Nat.gcd_dvd_left ..
  have hh := h.row_gcd hb hs hf he
  rw [previousRow,Nat.mul_assoc (Q p (z-1)),quot q (z-1)] at hh
  have hu := Nat.mul_le_mul_right u h.joint_half
  rw [←he] at hu
  have ht := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) hh
  have hv := term_mono (prev_index h.hq (by have := h.hz;omega : 1<z))
  have hi := Nat.mul_le_mul_left (Q p z) hv
  rw [interior,Nat.mul_sub,Nat.sub_mul]
  omega

theorem Peak.pack_odd_charge (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b) (hq : 29≤q) :
    (12*Q 2 z-1)*a (2*q) < (Q q (z-1)-Q q z)*a (2*(z-1)) := by
  have hn := lt_index (by decide : 1<2) (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at hn
  have ht := h.before.pack_multiplier (h.pack_base hz hb hs hf).1 hq hn
  obtain ⟨ha,hc⟩ := ((h.crossing (by omega)).ridge_iff hb hs).mp hf
  have hh := h.symm.crossing (by omega)
  have hu := hh.pack_charge hb (oneSided_swap hs) (hh.reset hc ha hb)
  rw [Nat.mul_comm q 2] at hu
  have hv := Nat.le_mul_of_pos_right (Q q z) (interior_minimum (by decide : 1<2)
    (by omega : 1<z))
  have hl := positive (by omega : 0<2*q)
  have he := (h.pack_base hz hb hs hf).2
  have hi := Nat.mul_le_mul_right (a (2*q)) (by omega : 2≤12*Q 2 z)
  rw [←Nat.mul_assoc] at ht
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem Peak.pack_odd_gap (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : 29≤q) :
    11*a (2*q) < (Q q (z-1)-Q q z)*a (z-1) := by
  have hh := h.pack_odd_charge hz hb hs hf hq
  have hl := ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).1
  have hv := (h.pack_base hz hb hs hf).2
  rw [←quot 2 (z-1),hl,Nat.mul_left_comm] at hh
  apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 z)
  rw [←Nat.mul_assoc,Nat.mul_comm (Q 2 z)]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hh

end A211384Rounding
#print axioms A211384Rounding.Crossing.pack_charge
#print axioms A211384Rounding.Peak.pack_odd_charge
#print axioms A211384Rounding.Peak.pack_odd_gap
