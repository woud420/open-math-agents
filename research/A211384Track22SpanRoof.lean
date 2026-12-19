import A211384Track22SpanUniversal

/-!
# The preceding row controls the rise at the top of a peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def previousRow (p q z : Nat) := Q p (z-1)*Q q (z-1)*a (z-1)+a (p*q)

theorem Crossing.predecessor (h : Crossing p q z) :
    (z-1)*previousRow p q z≤z*a (p*q*z-1) := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have ht := Nat.mul_le_mul_right (a (q*(z-1))) h.previous
  rw [quot p (q*(z-1)),←Nat.mul_assoc p q,←quot q (z-1),←Nat.mul_assoc] at ht
  have hl := Nat.mul_lt_mul_of_pos_left (by omega : z-1<z)
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have ha := term_mono (by omega : p*q*(z-1)≤p*q*z-1)
  have hv := growth.scale (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)) (z-1)
  rw [Nat.mul_comm (z-1) (p*q)] at hv
  have hu := Nat.mul_le_mul_left (z-1) (Nat.le_trans ht ha)
  rw [previousRow,Nat.mul_add]
  rw [Nat.sub_mul z 1 (a (p*q*z-1)),Nat.one_mul] at hu
  have := Nat.le_mul_of_pos_left (a (p*q*z-1)) (by omega : 0<z)
  omega

theorem Crossing.edge (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    T p q z*(Q p z*(2*a (q*z-1)))<G p q z*previousRow p q z := by
  have hz := h.hz
  have he := (h.ridge_reset hb hs hf).1
  have hv := (Test.oneSided_previous hs (pitch_pos h.hp (by omega : 0<z))
    (pitch_pos h.hq (by omega)) h.left_positive hb hf h.valid).1
  simp only [test] at hv
  rwa [reset_quotient he]


theorem Crossing.side_top (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    2*(a (p*q*z)*a (q*z-1))<previousRow p q z*a (q*z) := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have ha := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (top_bound hp hq hz h.drop))
    (h.edge hb hs hf)
  have he := balance hp hq hz
  rw [Nat.mul_assoc (Q p z),quot] at he
  have hh := Nat.mul_lt_mul_of_pos_right ha (positive (Nat.mul_pos (by omega : 0<q) (by omega : 0<z)))
  rw [Nat.mul_assoc (H ..),Nat.mul_assoc (Q p z),Nat.mul_comm (2*_),
    ←Nat.mul_assoc (Q p z),←Nat.mul_assoc (H ..),←he,Nat.mul_assoc (G ..),Nat.mul_assoc (G ..)] at hh
  have ht := Nat.lt_of_mul_lt_mul_left hh
  rwa [Nat.mul_left_comm] at ht

theorem Crossing.side_factor (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    2*(z-1)*(a (p*q*z)*a (q*z-1))<z*(a (p*q*z-1)*a (q*z)) := by
  have hz := h.hz
  have hv := Nat.mul_lt_mul_of_pos_left (h.side_top hb hs hf) (by omega : 0<z-1)
  rw [Nat.mul_left_comm (z-1) 2,←Nat.mul_assoc 2,←Nat.mul_assoc (z-1)] at hv
  rw [←Nat.mul_assoc z]
  exact Nat.lt_of_lt_of_le hv (Nat.mul_le_mul_right _ h.predecessor)

end A211384Rounding
#print axioms A211384Rounding.Crossing.predecessor
#print axioms A211384Rounding.Crossing.edge
#print axioms A211384Rounding.Crossing.side_top
#print axioms A211384Rounding.Crossing.side_factor
