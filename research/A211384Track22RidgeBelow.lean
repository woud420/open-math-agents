import A211384Track22RidgePrevious

/-!
# A prime below the base forces a large jump there
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.ridge_below (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    (p<z → Q p z≤Q p (z-1)) ∧ (q<z → Q q z≤Q q (z-1)) := by
  have hz := h.hz
  have hp := h.hp
  have hq := h.hq
  obtain ⟨hu,hv,_⟩ := h.ridge_reset hb hs hf
  rw [reset_quotient hu,reset_quotient hv]
  obtain ⟨hh,hi⟩ := Test.oneSided_previous hs (pitch_pos hp (by omega))
    (pitch_pos hq (by omega)) h.left_positive hb hf h.valid
  simp only [test] at hh hi
  constructor
  · intro hl
    have ht := Nat.mul_lt_mul_of_pos_left hl (by omega : 0<q)
    rw [Nat.mul_comm q p] at ht
    exact ridge_row h.joint_half (by rw [quot];exact term_mono (prev_index hq (by omega)))
      (term_mono (by omega)) hh
  intro hl
  have ht := Nat.mul_lt_mul_of_pos_left hl (by omega : 0<p)
  rw [Nat.mul_comm (2*_ ) (K q z),Nat.mul_comm (Q p (z-1))] at hi
  exact ridge_row h.joint_half (by rw [quot];exact term_mono (prev_index hp (by omega)))
    (term_mono (by omega)) hi

theorem ridge_double (hp : 1<p) (hz : 3≤z) (hl : Q p z≤Q p (z-1))
    (hh : 2*a (p*z-1)<a (p*z)) : 2*a (z-1)<a z := by
  have hv := Nat.le_trans (Nat.mul_le_mul_right (a (z-1)) hl)
    (by rw [quot];exact term_mono (prev_index hp (by omega)) :
      Q p (z-1)*a (z-1)≤a (p*z-1))
  have hi := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hv) hh
  rw [Nat.mul_left_comm 2,←quot p z] at hi
  exact Nat.lt_of_mul_lt_mul_left hi

theorem Crossing.ridge_triple (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hl : p<z ∨ q<z) :
    2*a (z-1)<a z ∧ a z=modulus z ∧ a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z) := by
  obtain ⟨he,hg,hu,hv⟩ := h.ridge_reset hb hs hf
  obtain ⟨ha,hb⟩ := h.ridge_below hb hs hf
  have hh := hl.elim (fun hi=>ridge_double h.hp h.hz (ha hi) hu)
    (fun hi=>ridge_double h.hq h.hz (hb hi) hv)
  exact ⟨hh,reset_large h.hz hh,he,hg⟩

end A211384Rounding
#print axioms A211384Rounding.Crossing.ridge_below
#print axioms A211384Rounding.ridge_double
#print axioms A211384Rounding.Crossing.ridge_triple
