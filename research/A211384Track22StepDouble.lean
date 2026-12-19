import A211384Track22StepInside

/-!
# A passing test forces at least exact doubling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.step_twice_left (h : Peak p q z) (hz : 24≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hl : z≤p) (hr : z≤q) :
    (2*a (z-1)-1)*Q p z<2*a (z-1)*Q p (z-1) := by
  have hc := h.crossing (by omega)
  have hh := (Test.oneSided_previous hs (pitch_pos hc.hp (by omega))
    (pitch_pos hc.hq (by omega)) hc.left_positive hb hf hc.valid).1
  simp only [test] at hh
  rw [←reset_quotient (hc.ridge_reset hb hs hf).1] at hh
  have hn := lt_index hc.hp (by have := Nat.mul_pos (by omega : 0<q) (by omega : 0<z);omega : 0<q*z)
  rw [←Nat.mul_assoc] at hn
  have hv := h.before.step_inside hz h.pair.right hr hn
  rw [←Nat.mul_assoc,Nat.mul_right_comm] at hv
  have ha := Nat.le_trans (Nat.mul_le_mul_right (2*a (z-1)) (h.ridge_origin (.inl (by omega))))
    (by rw [Nat.mul_right_comm,Nat.mul_assoc];exact Nat.mul_le_mul_left _ hv :
      Q p z*a q*(2*a (z-1)) ≤ Q p z*a (q*z-1))
  exact A211384Rounding.ridge_width hc.joint_half
    (by rw [quot];exact term_mono (prev_index hc.hq (by omega))) ha hh
    (by have := positive (by omega : 0<z-1);omega)

theorem Peak.step_twice (h : Peak p q z) (hz : 24≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    2*a (z-1)≤a z := by
  apply Nat.le_of_not_lt
  intro hx
  obtain ⟨hl,hr,_⟩ := h.ridge_slot (by omega) hb hs hf (Nat.le_of_lt hx)
  have ht := h.step_twice_left hz hb hs hf hl hr
  have hc := h.crossing (by omega)
  have hv := (hc.ridge_reset hb hs hf).2.2.1
  have hm := term_mono (prev_index hc.hp (by omega : 1<z))
  rw [Nat.mul_assoc,Nat.mul_comm (a (z-1)),quot] at ht
  have hu := Nat.mul_le_mul_right (Q p z) (by omega : a z≤2*a (z-1)-1)
  rw [Nat.mul_comm (a z),quot] at hu
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.step_twice_left
#print axioms A211384Rounding.Peak.step_twice
